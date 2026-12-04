"""R134: class data of Q(sqrt(-2143)) and the step of adic.md 2.8(d): Wbar(0) in [1 - 33, 1], Wbar 2-invariant on
Z_2143 with orbits of size 51, sum 64 and sum of squares 4096. usage: python check_2143.py"""
from r134nt import class_number_forms, class_number_dirichlet, class_order_prime_over_2, order
p = 2143
print('h(-2143)=', class_number_forms(-p), class_number_dirichlet(p), ' ord[P]=', class_order_prime_over_2(p), ' ord_p(2)=', order(2, p))
print('w=', 3 * 11 * 2143, ' |K|=', 3 * 11)
c = [x for x in range(-32, 2) if (x - 64) % 51 == 0]; s = [x for x in range(-32, 2) if (x * x - 4096) % 51 == 0]
print('candidates from the sum:', c, ' from the square sum:', s, ' (64-x)/51 for these:', [(64 - x) / 51 for x in s])
