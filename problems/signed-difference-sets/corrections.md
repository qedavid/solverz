# Corrections

Where the source is wrong or behind, as the user approved. Not Solutions; sent to its maintainer only on the user's approval.

| Instances | Source says | What holds | Evidence | Sent |
|---|---|---|---|---|
| N10864, N12056, N13963, N16190, N18527, N19488, N49190 | Open @ sds.json e3bf810: SDS(211,106,51), (223,112,54), (239,120,58), (251,126,61), (263,132,64), (271,136,66), (419,210,103), each cyclic | exists | Gordon's paper Prop 2.3 (Paley and zero, prime v ≡ 3 mod 4); our sets O71–O77, Lean `SignedDifferenceSets.Answer.N<id>.hasSDS`; refuter SURVIVES ([R7](reviews/R7.md)) | P1 v1 → D. M. Gordon (email), 2026-11-09 |
| N67 | Open @ sds.json e3bf810: SDS(27,14,5,[3,3,3]) | exists | Gordon's paper Prop 2.3 (Paley and zero in GF(27)); Lean `SignedDifferenceSets.Answer.N67.hasSDS`; refuter SURVIVES ([R7](reviews/R7.md), [R2](reviews/R2.md)) | P1 v1 → D. M. Gordon (email), 2026-11-09 |
| N73 | Open @ sds.json e3bf810: SDS(27,17,8,[3,3,3]) | exists | Gordon's paper Thm 4.1 (prime power pair q = 3, GF(3) + GF(9)); Lean `SignedDifferenceSets.Answer.N73.hasSDS`; refuter SURVIVES ([R7](reviews/R7.md)) | P1 v1 → D. M. Gordon (email), 2026-11-09 |
| N49624 | Open @ sds.json e3bf810: SDS(421,316,25,[421]) | exists | He–Chen–Ge Prop 5.5(2) (quartic residue classes, s = −15); our set O78, Lean `SignedDifferenceSets.Answer.N49624.hasSDS`; refuter SURVIVES ([R7](reviews/R7.md)) | P1 v1 → D. M. Gordon (email), 2026-11-09 |
| N14471 | Open @ sds.json e3bf810: SDS(243,82,1,[3,3,3,3,3]) | exists | He–Chen–Ge Thm 4.1 at m = 2 with x₁ = 0 (their Example 4.2 as printed, x₁ = (1,0), is not a signed set); our set O102, Lean `SignedDifferenceSets.Answer.N14471.hasSDS`; refuter: the construction stands, the citation must be Thm 4.1 with x₁ = 0 ([R7](reviews/R7.md)) | P1 v1 → D. M. Gordon (email), 2026-11-09 |
| N14604, N31832, N63319 | Open @ sds.json e3bf810: SDS(243,122,59,[3,3,3,3,3]), (343,172,84,[7,7,7]), (475,241,120,[5,95]) | exists | Gordon's paper Prop 2.3 (Paley and zero; N14604, N31832) and Thm 4.1 (q = 19, r = 25; N63319); our sets O105–O107, Lean `SignedDifferenceSets.Answer.N14604.hasSDS`, `…N31832.hasSDS`, `…N63319.hasSDS`; refuter SURVIVES ([R7](reviews/R7.md)); still Open in 0363d5b; approved 2026-11-26 (P5) | — |
| N63320 | Yes @ sds.json e3bf810: SDS(475,241,120,[475]) (Prime Power Pair, no stored set) | none | Lean `SignedDifferenceSets.Tests.n63320_not_hasSDS` (C72, C91; R67, R88); Gordon fixed it upstream in 0363d5b (2026-11-12: No, Orbit exhaust; the C₅ × C₉₅ row renamed [5,5,19]) | — (fixed upstream) |
