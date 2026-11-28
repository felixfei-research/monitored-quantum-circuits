"""Independent integration checks for the complete monitored Haar model.

Direct physical evolution uses every raw per-layer projection.  A separate
tensor contraction uses pure normalized edge resources and Choi POVM bras.
Complex product inputs, redundant idle-endpoint records, and measurements
after the final layer are included.  These finite diagnostics supplement,
but do not replace, the algebraic proof in monitored_born_entropy_audit.md.
"""
from itertools import product
from fractions import Fraction
import json
import numpy as np

rng = np.random.default_rng(271120261)


def haar(dim):
    z = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
    u, r = np.linalg.qr(z)
    phases = np.diag(r)
    return u * (phases / np.abs(phases))[None, :]


def setup(q, length, depth):
    inputs = []
    for _ in range(length):
        v = rng.normal(size=q) + 1j * rng.normal(size=q)
        inputs.append(v / np.linalg.norm(v))
    gates = []
    site_intervals = [[] for _ in range(length)]
    for t in range(1, depth + 1):
        start = 0 if t % 2 else 1
        for left in range(start, length - 1, 2):
            g = len(gates)
            gates.append((t, left, haar(q * q)))
            for site in (left, left + 1):
                site_intervals[site].append((t, g))
    opportunity_to_edge = {}
    edges = []
    for site, intervals in enumerate(site_intervals):
        assert intervals[0][0] == 1
        for j, (begin, gate) in enumerate(intervals):
            end = intervals[j + 1][0] if j + 1 < len(intervals) else depth + 1
            edge = (gate, site)
            edges.append((edge, begin, end))
            for t in range(begin, end):
                opportunity_to_edge[t, site] = edge
    assert len(edges) == 2 * len(gates)
    assert len(opportunity_to_edge) == length * depth
    assert max(end - begin for _, begin, end in edges) <= 2
    return inputs, gates, opportunity_to_edge, edges


def direct_evolution(q, length, depth, inputs, gates, raw_record):
    state = inputs[0]
    for v in inputs[1:]:
        state = np.kron(state, v)
    state = state.reshape([q] * length)
    for t in range(1, depth + 1):
        for gate_t, left, unitary in gates:
            if gate_t != t:
                continue
            # Contiguous pair action by a direct reshaping matrix product.
            x = state.reshape(q ** left, q * q, q ** (length - left - 2))
            state = np.einsum('ab,xby->xay', unitary, x).reshape([q] * length)
        for site in range(length):
            if (t, site) in raw_record:
                mask = np.zeros(q)
                mask[raw_record[t, site]] = 1
                shape = [1] * length
                shape[site] = q
                state = state * mask.reshape(shape)
    return state.reshape(-1)


def tensor_resource(q, length, inputs, gates, effective_labels):
    factors = []
    previous = [None] * length
    index = 0
    for g, (_, left, unitary) in enumerate(gates):
        ins = [index, index + 1]
        outs = [index + 2, index + 3]
        index += 4
        # <u_U| = vec(U)/sqrt(D), sqrt(effect)=D<u_U| = q vec(U).
        factors.extend([q * unitary.reshape(q, q, q, q), outs + ins])
        for offset in (0, 1):
            site = left + offset
            if previous[site] is None:
                factors.extend([inputs[site], [ins[offset]]])
            else:
                prev_g, prev_index = previous[site]
                edge = (prev_g, site)
                if edge in effective_labels:
                    bond = np.zeros((q, q))
                    label = effective_labels[edge]
                    bond[label, label] = 1
                else:
                    bond = np.eye(q) / np.sqrt(q)
                factors.extend([bond, [prev_index, ins[offset]]])
            previous[site] = (g, outs[offset])
    output_indices = []
    for site, (prev_g, prev_index) in enumerate(previous):
        output_indices.append(index)
        edge = (prev_g, site)
        if edge in effective_labels:
            bond = np.zeros((q, q))
            label = effective_labels[edge]
            bond[label, label] = 1
        else:
            bond = np.eye(q) / np.sqrt(q)
        factors.extend([bond, [prev_index, index]])
        index += 1
    return np.einsum(*factors, output_indices, optimize=True).reshape(-1)


def check_case(q, length, depth, measured):
    inputs, gates, mapping, edges = setup(q, length, depth)
    measured = sorted(measured)
    effective_edges = sorted(set(mapping[key] for key in measured))
    k = len(effective_edges)
    max_amplitude_error = 0.0
    max_density_error = 0.0
    total_born = 0.0
    total_restored = 0.0
    for labels in product(range(q), repeat=k):
        effective = dict(zip(effective_edges, labels))
        raw = {key: effective[mapping[key]] for key in measured}
        physical = direct_evolution(q, length, depth, inputs, gates, raw)
        resource = tensor_resource(q, length, inputs, gates, effective)
        max_amplitude_error = max(max_amplitude_error, float(np.max(np.abs(
            resource - q ** (k / 2) * physical))))
        born = float(np.vdot(physical, physical).real)
        restored = float(np.vdot(resource, resource).real) / q ** k
        max_density_error = max(max_density_error, abs(restored - born))
        total_born += born
        total_restored += restored
    # Deliberately inconsistent histories have identically zero physical weight.
    zero_weight_error = 0.0
    inconsistent_checked = 0
    by_edge = {}
    for key in measured:
        by_edge.setdefault(mapping[key], []).append(key)
    for keys in by_edge.values():
        if len(keys) < 2:
            continue
        raw = {key: 0 for key in measured}
        raw[keys[-1]] = 1
        state = direct_evolution(q, length, depth, inputs, gates, raw)
        zero_weight_error = max(zero_weight_error, float(np.linalg.norm(state)))
        inconsistent_checked += 1
    return dict(q=q, length=length, depth=depth, gates=len(gates),
                raw_measurements=len(measured), effective_measurements=k,
                compatible_outcome_strings=q ** k,
                amplitude_error=max_amplitude_error,
                restored_probability_error=max_density_error,
                total_born=total_born, total_restored=total_restored,
                inconsistent_histories_checked=inconsistent_checked,
                inconsistent_history_norm=zero_weight_error,
                endpoint_interval_lengths=sorted(set(
                    end - begin for (gate, site), begin, end in edges
                    if site in (0, length - 1))))


def constants():
    q = 256
    gamma_upper = Fraction(257, 256)
    tau_upper = Fraction(47, 512)
    theta_upper = 8 * gamma_upper ** 3 * tau_upper
    assert gamma_upper ** 4 < 2
    assert theta_upper < Fraction(3, 4)
    assert Fraction(3, 4) ** 4 < Fraction(1, 2)
    # At L=128, sqrt(k)*128*2^(-L/8)=1/32; exponent decreases thereafter.
    epsilon_bound_L128 = Fraction(128, 1) * Fraction(1, 2) ** 12
    entropy_ratio_L128 = Fraction(1, 32) - Fraction(3, 2 * 128)
    assert epsilon_bound_L128 == Fraction(1, 32)
    assert entropy_ratio_L128 >= Fraction(1, 64)
    assert Fraction(q**4, q**4 - 1) < gamma_upper**2
    return dict(gamma_upper=str(gamma_upper), theta_upper=str(theta_upper),
                theta_float=float(theta_upper), epsilon_bound_L128=str(epsilon_bound_L128),
                entropy_in_ln2L_at_L128=str(entropy_ratio_L128),
                claimed_entropy_in_ln2L='1/64', all_larger_L='monotone elementary bounds')


if __name__ == '__main__':
    cases = [
        check_case(2, 4, 4, {(1, 0), (2, 0), (1, 3), (2, 3),
                             (3, 0), (4, 0), (4, 1), (4, 2), (4, 3)}),
        check_case(3, 4, 3, {(1, 0), (2, 0), (1, 2), (2, 1), (3, 0), (3, 3)}),
        check_case(2, 6, 3, {(1, 0), (2, 0), (1, 5), (2, 5), (3, 2), (3, 3)}),
    ]
    for case in cases:
        assert case['amplitude_error'] < 1e-12
        assert case['restored_probability_error'] < 1e-12
        assert abs(case['total_born'] - 1) < 1e-12
        assert abs(case['total_restored'] - 1) < 1e-12
        assert case['inconsistent_history_norm'] < 1e-12
    print(json.dumps(dict(cases=cases, constants=constants(),
                         purpose='Finite normalization diagnostics, not a numerical proof of the theorem.'),
                     indent=2))
