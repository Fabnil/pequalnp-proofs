from random import Random


REGISTER_BITS = 4
REGISTER_MASK = (1 << REGISTER_BITS) - 1
BLOCK_LENGTH = 512


def parity(value):
    return bin(value).count("1") % 2


def uniform(control, sign):
    return (control << REGISTER_BITS) | (sign * REGISTER_MASK)


def projected_output(state, sign):
    control = state >> REGISTER_BITS
    tail_mask = (1 << (REGISTER_BITS - 1)) - 1
    if (state >> (REGISTER_BITS - 1)) & 1 == sign:
        return (control << (REGISTER_BITS - 1)) | (state & tail_mask)
    return ((1 - sign) << (REGISTER_BITS - 1)) | (control * tail_mask)


def run_case(rng, case):
    mix = rng.randrange(1 << REGISTER_BITS)
    signs = rng.randrange(1, 16) | 1
    if case % 3 == 0:
        pairs = [(7, 8)]
    elif case % 3 == 1:
        pairs = [(7, 8), (8, 10)]
    else:
        pairs = [(rng.randrange(12), rng.randrange(12)) for _ in range(4)]

    def sign(index):
        return parity(index & signs)

    def feedback(index, offset, state):
        address = index * BLOCK_LENGTH + offset
        clock = sum(((address >> i) & 1) * ((address >> j) & 1) for i, j in pairs) % 2
        # Feedback factors through the projected output, preserving order on every fibre.
        return parity(projected_output(state, sign(index)) & mix) ^ clock

    def step(index, offset, state):
        return 2 * projected_output(state, sign(index)) + feedback(index, offset, state)

    def inactive(index):
        raw = uniform(1 - sign(index), 1 - sign(index))
        return (raw & ~1) | feedback(index, BLOCK_LENGTH - 1, raw)

    def code(index):
        return sorted((uniform(0, sign(index)), uniform(1, sign(index)), inactive(index)))

    state_checks = 0
    identity_checks = 0
    mode_counts = [0, 0, 0]
    for index in range(1, 8):
        colour = sign(index)
        target = code(index)
        support = [
            [u for u in range(BLOCK_LENGTH) if feedback(index, u, uniform(c, colour)) != colour]
            for c in range(2)
        ]

        def direct(state):
            for offset in range(BLOCK_LENGTH):
                state = step(index, offset, state)
            return state

        def predicted(state):
            control = state >> REGISTER_BITS
            stream = [(state >> i) & 1 for i in reversed(range(REGISTER_BITS))]
            initial_wrong = next((j for j, bit in enumerate(stream) if bit != colour), None)
            if initial_wrong is None:
                if not support[control]:
                    return uniform(control, colour)
                first = support[control][0]
                first_inactive = first + REGISTER_BITS
                state = step(index, first, state)
                for offset in (first + 1, first + 2):
                    state = step(index, offset, state)
                    stream.append(state & 1)
                next_bits = stream[-2:]
            else:
                first_inactive = initial_wrong
                for offset in range(max(0, initial_wrong + 3 - REGISTER_BITS)):
                    state = step(index, offset, state)
                    stream.append(state & 1)
                next_bits = stream[initial_wrong + 1:initial_wrong + 3]

            if control != colour:
                return inactive(index)
            raw = (control << REGISTER_BITS) | ((1 - colour) << (REGISTER_BITS - 1))
            for i, bit in enumerate(next_bits, start=2):
                raw |= bit << (REGISTER_BITS - i)
            retry = feedback(index, first_inactive, raw)
            later_discrepancy = support[1-control] and support[1-control][-1] > first_inactive
            if retry != colour or later_discrepancy:
                return inactive(index)
            return uniform(1 - control, colour)

        for state in range(1 << (REGISTER_BITS + 1)):
            output = direct(state)
            assert output in target and output == predicted(state), (case, index, state, output)
            state_checks += 1
            mode_counts[target.index(output)] += 1
        induced = [target.index(direct(state)) for state in code(index - 1)]
        identity = not any(support) and (sign(index - 1) == colour or inactive(index - 1) & 1 == colour)
        assert (induced == [0, 1, 2]) == identity, (case, index, induced, identity)
        identity_checks += 1
    return state_checks, identity_checks, mode_counts


if __name__ == "__main__":
    seeded = Random(14063)
    outcomes = [run_case(seeded, case) for case in range(48)]
    print("canonical / retry checks", sum(checks for checks, _, _ in outcomes))
    print("ordinal output counts", [sum(counts[i] for _, _, counts in outcomes) for i in range(3)])
    print("macro identity checks", sum(checks for _, checks, _ in outcomes))
