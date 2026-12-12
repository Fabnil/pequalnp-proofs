from itertools import product


def evaluate(tree, assignment):
    kind = tree[0]
    if kind == "leaf":
        return assignment[tree[1]] ^ tree[2]
    if kind == "const":
        return tree[1]
    table, left, right = tree
    left_value = evaluate(left, assignment)
    right_value = evaluate(right, assignment)
    return table[left_value + 2 * right_value]


def compile_tree(tree, weight, limit):
    kind = tree[0]
    if kind == "leaf":
        return [lambda value, assignment: value + weight * (assignment[tree[1]] ^ tree[2])]
    if kind == "const":
        return [lambda value, _: value + weight * tree[1]]
    table, left, right = tree
    pad = abs(weight)
    input_stride = limit + pad + 1
    output_stride = input_stride + 2 * pad

    def mark(value, _):
        if value >= 4 * input_stride:
            return value + 8 * pad
        group, payload = divmod(value, input_stride)
        return output_stride * group + payload + pad + weight * table[group]

    for value in range(4 * input_stride + 1):
        assert value <= mark(value, None) <= value + 8 * pad
        assert mark(value, None) < mark(value + 1, None)

    reverse_limit = 12 * input_stride
    return (
        compile_tree(left, input_stride, limit)
        + compile_tree(right, 2 * input_stride, limit + input_stride)
        + [mark]
        + compile_tree(right, -2 * output_stride, reverse_limit)
        + compile_tree(left, -output_stride, reverse_limit)
        + [lambda value, _: value - pad]
    )


def run(phases, value, assignment):
    for phase in phases:
        value = phase(value, assignment)
        assert value >= 0
    return value


def check():
    leaves = [("leaf", index, index % 2) for index in range(4)]
    conjunction = ((0, 0, 0, 1), leaves[0], leaves[1])
    equality = ((1, 0, 0, 1), leaves[2], leaves[3])
    one = ("const", 1)
    left = ((0, 1, 1, 1), conjunction, equality)
    right = ((1, 1, 1, 0), equality, one)
    nested = ((0, 1, 1, 0), left, right)
    forest = [conjunction, equality, one, left, right, nested]

    count = 0
    for tree in forest:
        for weight in range(-3, 4):
            plan = compile_tree(tree, weight, 6)
            for assignment in product(range(2), repeat=4):
                result = evaluate(tree, assignment)
                for value in range(7):
                    expected = value + weight * result
                    if expected >= 0:
                        assert run(plan, value, assignment) == expected
                        count += 1
        prefix = compile_tree(tree, 1, 0)
        suffix = compile_tree(tree, 1, 2)
        for assignment in product(range(2), repeat=4):
            result = evaluate(tree, assignment)
            start = run(prefix, 0, assignment)
            assert start == result
            assert run(suffix, 2 * start, assignment) == 3 * result
            assert run(suffix, 2, assignment) == 2 + result
    print("checked signed translations", count)
    print("checked both endpoint computations", len(forest) * 16)
    print("checked consecutive mark entries and both ends of the affine continuation in all generated phases")


if __name__ == "__main__":
    check()
