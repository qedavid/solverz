from a2brute import run
run([2, 2, 2], [], [1, 0, 0], 16, 4, 'BELOW edge Z2^3 (control, must show violations)')
run([2, 2], [], [1, 0], 4, 2, 'BELOW edge Z2^2, a=1 (control)')
run([2], [7], [1], 4, 2, 'Z2 x Z7, 2 not s.c. (control)')
run([2], [7], [1], 16, 4, 'Z2 x Z7, 2 not s.c. (control)')
run([4, 2], [], [2, 0], 16, 4, 'edge Z4xZ2 (ideator a2check case)')
run([4, 2], [], [2, 0], 144, 12, 'edge Z4xZ2')
