import P196.Actual196NongrowthAdjacency.H59994RetainedRows
open SevenColumn
set_option autoImplicit false
set_option Elab.async false

example :
    prefixPredecessors [2,9,9,9,12] = [[1,4,9,9,16],[1,4,9,14,15],[1,4,14,14,5],[11,7,2,7,5],[11,7,2,7,14],[11,7,2,16,5],[11,7,2,16,14],[11,7,11,7,5],[11,7,11,7,14],[11,7,11,16,5],[11,7,11,16,14],[11,16,2,7,5],[11,16,2,7,14],[11,16,2,16,5],[11,16,2,16,14],[11,16,11,7,5],[11,16,11,7,14],[11,16,11,16,5],[11,16,11,16,14]] :=
  P196.Actual196NongrowthAdjacency.H59994RetainedRows.retained_row_0

#print axioms P196.Actual196NongrowthAdjacency.H59994RetainedRows.retained_row_0

example :
    prefixPredecessors [2,14,14,4,2] = [[1,7,7,2,1]] :=
  P196.Actual196NongrowthAdjacency.H59994RetainedRows.retained_row_1

#print axioms P196.Actual196NongrowthAdjacency.H59994RetainedRows.retained_row_1

example :
    prefixPredecessors [2,14,14,9,1] = [[1,7,7,4,10]] :=
  P196.Actual196NongrowthAdjacency.H59994RetainedRows.retained_row_2

#print axioms P196.Actual196NongrowthAdjacency.H59994RetainedRows.retained_row_2

example :
    prefixPredecessors [1,7,7,2,1] = [[10,6,1,1,0],[10,6,1,10,0],[10,6,1,10,9],[10,6,10,1,0],[10,6,10,10,0],[10,6,10,10,9],[10,15,1,1,0],[10,15,1,10,0],[10,15,1,10,9],[10,15,10,1,0],[10,15,10,10,0],[10,15,10,10,9]] :=
  P196.Actual196NongrowthAdjacency.H59994RetainedRows.retained_row_3

#print axioms P196.Actual196NongrowthAdjacency.H59994RetainedRows.retained_row_3

example :
    prefixPredecessors [1,7,7,4,10] = [[10,6,1,3,7],[10,6,1,3,16],[10,6,1,12,7],[10,6,1,12,16],[10,6,10,3,7],[10,6,10,3,16],[10,6,10,12,7],[10,6,10,12,16],[10,15,1,3,7],[10,15,1,3,16],[10,15,1,12,7],[10,15,1,12,16],[10,15,10,3,7],[10,15,10,3,16],[10,15,10,12,7],[10,15,10,12,16]] :=
  P196.Actual196NongrowthAdjacency.H59994RetainedRows.retained_row_4

#print axioms P196.Actual196NongrowthAdjacency.H59994RetainedRows.retained_row_4
