"""N3806 on Q = [2,32] with H90's independent checker, value lists supplied: d<=16 from qimg's own exact lists,
d = 32 from the hand derivation (sct.n100_list reduced to the power basis of length 16)."""
import sys, qimg_h90copy as Q, sct
from listcheck import reduce
key, P = Q.params('N3806', [2, 32])
L32 = sorted({reduce(a, 32) for a in sct.n100_list(32)})
r = Q.search([2, 32], tlimit=1800, lists={32: [tuple(x) for x in L32]}, **P)
print('RESULT N3806 Q=[2,32]', r['result'], 'nodes=%d sols=%d time=%.1f complete=%s' % (r['nodes'], r['sols'], r['time'], r.get('complete')))
