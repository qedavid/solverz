module

public import SignedDifferenceSets.O33.XorCube

/-!
# O33: a (4096, 2146, 1122) SDS in C₂¹²

Object O33 (`objects/O33.txt`): `P − {0}` with `P` an NL₆₄(33) PDS, 30 norm classes of
GF(2¹²); `P` is a PDS with parameters (λ′, μ) = (1124, 1122), so C11 (`IsPDS.hasSDS`) applies.
The PDS check is one `decide +kernel` on `XorCube.cube` (a few seconds).
-/

@[expose] public section

namespace SignedDifferenceSets.O33

/-- C₂¹², numbered with the first factor most significant, as in `objects/O33.txt`. -/
abbrev G :=
  ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ×
    ZMod 2 × ZMod 2

-- One instance search over all twelve factors fails; layer by layer it succeeds.
instance decidableEqG : DecidableEq G :=
  have : DecidableEq (ZMod 2 × ZMod 2) := inferInstance
  have : DecidableEq (ZMod 2 × ZMod 2 × ZMod 2) := inferInstance
  have : DecidableEq (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) := inferInstance
  have : DecidableEq (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) := inferInstance
  have : DecidableEq (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) := inferInstance
  have : DecidableEq (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ×
      ZMod 2) :=
    inferInstance
  have : DecidableEq (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ×
      ZMod 2 × ZMod 2) :=
    inferInstance
  have : DecidableEq (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ×
      ZMod 2 × ZMod 2 × ZMod 2) :=
    inferInstance
  have : DecidableEq (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ×
      ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :=
    inferInstance
  have : DecidableEq (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ×
      ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :=
    inferInstance
  inferInstance

-- A literal cannot span lines.
set_option linter.style.longLine false in
/-- Object O33's plus elements, as bits over the element numbers of `Indexed`. -/
def plus : ℕ := 0x70663f6758544ac81826842f20d5e9673609daae8a146db121d85b40a7d40abcc7e9ab4dcab5492c2e97455bec4af3011d99526faa23db69a979eaf7baba7719d70c9759e886bfad853a5f4de54975a540d75559b9e54d4c55de9a2915907e42a695d69bbbb9ecebc2578706ca643cb5a104b5fdb37d5b35d8179e5bee4ad88c19298ddb28eb88b47669d56a1708996ef2832f6788590715c7f5abd75755f1696f9ba43727751e503da6dafe65a2391b1e6376d1ddd49ac87ad93a439eb9399bafdb944784be792bf8dc65e69042dd20a0aab261617fe5e8a5506d66a1fd5b74292ff1e98a6b8a58d0775796d9e49aa42aa5197d119e44919550917666b2555a708ce1133c7ab089bc70e1e393b3e4fff8cfd32395ee27ef0eb76363a1ad2f952fc7cc3aecc359f4fd09363ec93cffe1fcbb86f4b11cf76fff0b333833d2254f37c3fd74b3bfcfc3bb9c80e068f0115e5879880fff83e8d3c11bf997f9f073c24b63ab95fccbc688bcb367ff070ccb256e5ef67fb220c58489c1b1802f814beb7f0fece3f7c3f7f2518fda650c47fe1eff5b84c3ecb84016864fca7cb26c24e05c7f6e3338ccfc259750aa7a78bf06f11ef5b133c6f309308250d513c7bc5d233916fb816537eb5130c40f10740174bac1e887dfc4bb1693807278aef6013d77b16c7f27118b8bcbecb47ff2f92fb709ccc4d460a045b31a37c2801bf71f167c

/-- The PDS `P`: object O33's plus elements; its minus element is `0`. -/
def pds : Finset G := XorCube.finsetOf plus

theorem xorIndexed : XorCube.XorIndexed G 12 :=
  .prod (.prod (.prod (.prod (.prod (.prod (.prod (.prod (.prod (.prod (.prod
    XorCube.xorIndexed_zmod2))))))))))

/-- `plus` spread to 16-bit digits. -/
def spreadPlus : ℕ := XorCube.spread plus (2 ^ 12)

set_option maxRecDepth 100000 in
-- `decide +kernel` walks all 4096 shifts.
theorem cube_ok : XorCube.cube 12 plus spreadPlus 1124 1122 12 0 spreadPlus = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem card_ok : XorCube.sumDig 12 spreadPlus = 2145 := by
  decide +kernel

theorem isPDS : IsPDS pds 1124 1122 :=
  XorCube.isPDS_of_cube xorIndexed (by norm_num) (by decide +kernel) cube_ok

theorem card_pds : pds.card = 2145 := by
  rw [pds, XorCube.card_finsetOf xorIndexed (by norm_num)]
  exact card_ok

/-- Object O33 as a sign vector: `+1` on `P`, `−1` at `0`. -/
def sds : G → SignType := minusZero pds

theorem isSDS : IsSDS 2146 1122 sds := by
  have := isPDS.isSDS_minusZero rfl
  rwa [card_pds] at this

/-- C₂¹² has a signed difference set with parameters (4096, 2146, 1122). -/
theorem hasSDS :
    HasSDS (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ×
      ZMod 2 × ZMod 2 × ZMod 2) 2146 1122 :=
  ⟨sds, isSDS⟩

end SignedDifferenceSets.O33
