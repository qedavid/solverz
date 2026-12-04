import SignedDifferenceSets.Multipliers.CW91
import SignedDifferenceSets.Multipliers.N11602
import SignedDifferenceSets.Multipliers.N21455
import SignedDifferenceSets.Multipliers.N31752
open SignedDifferenceSets
#print axioms Multipliers.N11602.not_isMultiplier_two
#print axioms Multipliers.N11602.not_exists_neg_two
#print axioms Multipliers.N11602.isMultiplier_five
#print axioms Answer.N11602.isSDS
#print axioms Multipliers.N21455.not_isMultiplier_two
#print axioms Multipliers.N21455.not_exists_neg_two
#print axioms Multipliers.N21455.not_isMultiplier_seven
#print axioms Multipliers.N21455.not_exists_neg_seven
#print axioms SetRows.N21455.isSDS
#print axioms Multipliers.N31752.not_isMultiplier_two
#print axioms Multipliers.N31752.not_exists_neg_two
#print axioms SetRows.N31752.isSDS
#print axioms Multipliers.CW91.isSDS
#print axioms Multipliers.CW91.not_isMultiplier_two
#print axioms Multipliers.CW91.not_exists_neg_two
#print axioms Multipliers.CW91.not_isMultiplier_three
#print axioms Multipliers.CW91.not_exists_neg_three
#check @Multipliers.N11602.not_isMultiplier_two
#check @Multipliers.N21455.not_exists_neg_seven
#check @Multipliers.N31752.not_exists_neg_two
#check @Multipliers.CW91.not_exists_neg_three
#check @SetRows.N31752.isSDS
#print SetRows.N31752.sds
#print Multipliers.N21455.not_isMultiplier_seven
