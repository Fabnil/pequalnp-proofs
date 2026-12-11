from itertools import combinations_with_replacement, product


class Packet:
    def __init__(self, k, check_count):
        self.k = k
        self.p = 1 << (2*k + check_count + 3).bit_length()
        self.e = self.p-k-2
        self.m = 1 << k
        self.M = self.m << self.e
        self.limit = 16*self.m*self.M

    def left(self, work, rails):
        prefix = [1]*(self.e+1) if work >= self.limit//2 else rails[1:]
        return min(2*work+rails[0], self.limit-1), prefix+[1]

    def right(self, work, command):
        v, low = divmod(work, 2*self.m)
        b, t = divmod(low, self.m)
        a = v % 2
        upper = v-2*self.M if v >= 4*self.M else v//2
        out = 2*self.m*upper + self.m*(a & b) + (self.m//2)*(a ^ b)
        out += t//2 if not b else 0
        target, width, passed = command
        rails = [1, 1-b]
        rails += [((t >> i) & 1) if b else 1 for i in range(self.k-1, -1, -1)]
        rails += list(passed)
        rails += [int(((t//2) >> i & 1) == (target >> i & 1)) for i in range(width)]
        assert len(rails) <= self.e
        return out, rails+[1]*(self.e+2-len(rails))

    def seed(self, u, command):
        return self.right(4*self.m+2*u+1, command)

    def block(self, state, next_command):
        for _ in range(self.p):
            state = self.left(*state)
        for _ in range(self.p):
            state = self.right(state[0], next_command)
        return state


def check_right_order():
    packet = Packet(4, 5)
    checks = 0
    for v, target, pure in product((0, packet.M, 4*packet.M), range(4), (False, True)):
        start = 2*packet.m*v
        rows = [packet.right(start+i, (target, 2, (pure,))) for i in range(4*packet.m)]
        assert all(a <= b for a, b in zip(rows, rows[1:]))
        checks += len(rows)-1
    return checks


def nae(a, b, c):
    return a+b+c-a*b-b*c-c*a


def and_gate_pads(a, b, y, q):
    return (int(not y or a), int(not y or b), nae(y, 1-a, q), nae(1-q, 1-b, 0))


def run_commands(packet, u, commands):
    state = packet.seed(u, commands[0])
    for command, next_command in zip(commands, commands[1:] + [(0, 0, (False,))]):
        target, width, passed = command
        mask = (1 << width)-1
        u += int((u & mask) == (target & mask) and all(passed))
        state = packet.block(state, next_command)
        assert state == packet.seed(u, next_command)
    return u


def check_gate_scans():
    packet = Packet(5, 7)
    checked = 0
    for a, b, u in product((0, 1), (0, 1), range(4)):
        proposals = [(1+y, 3, and_gate_pads(a, b, y, q))
                     for y, q in product((0, 1), repeat=2)]
        assert run_commands(packet, u, proposals) == u + int(u == 1+(a & b))
        checked += len(proposals)
    return checked


def check_rectangles():
    block = 4
    packet = Packet(6, 7)
    checked = 0
    for old_map in combinations_with_replacement(range(block), block):
        for t in (0, 2):
            commands = [(t*block+i+step, 5, (step < block+old_map[i]-i,))
                        for i in range(block-1, -1, -1) for step in range(2*block)]
            for i in range(block):
                assert run_commands(packet, t*block+i, commands) == (t+1)*block+old_map[i]
                checked += len(commands)
    return checked


if __name__ == '__main__':
    print('Adjacent right-work and scratch comparisons:', check_right_order())
    print('Physical AND gate proposals with possible repeated slack witnesses:', check_gate_scans())
    print('Physical packets in shifted rectangular factorizations:', check_rectangles())
