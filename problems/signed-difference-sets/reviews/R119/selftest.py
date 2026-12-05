import sys; sys.path.insert(0,sys.argv[1]); from mycheck import check
# Known: (7,4,2) Singer DS {0,1,2,4}... as SDS with N empty: lambda for difference set is 2? {1,2,4} is (7,3,1): auto = k - ... SDS lambda = 1
print(check('SDS(7,3,1,[7])',[[1],[2],[4]],[]))          # expect ok
print(check('SDS(5,4,-1,[5])',[[1],[4]],[[2],[3]]))      # Paley: QR{1,4} +, nonres -; expect ok
print(check('SDS(5,4,-1,[5])',[[1],[2]],[[4],[3]]))      # broken; expect fail
print(check('SDS(4,1,0,[2,2])',[[0,0]],[]))              # trivial k=1 lambda=0 ok
print(check('SDS(4,1,0,[4])',[[0]],[[0]]))               # overlap
print(check('SDS(9,8,-1,[3,3])',[[0,1],[0,2],[1,0],[2,0]],[[1,1],[2,2],[1,2],[2,1]]))  # maybe
