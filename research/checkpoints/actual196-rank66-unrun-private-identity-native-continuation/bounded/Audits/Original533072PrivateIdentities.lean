import P196.RuntimeEvidence.Original533072PrivateIdentities

open Lean
open P196.RuntimeEvidence.Original533072PrivateIdentities

set_option autoImplicit false
set_option Elab.async false

example :
    mkPrivateNameCore auditModule rowsOwner = rowsInternal :=
  P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_private_identity

#check P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_private_identity
#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_private_identity

example :
    mkPrivateNameCore auditModule initialsOwner = initialsInternal :=
  P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_private_identity

#check P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_private_identity
#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_private_identity

example :
    privateToUserName rowsInternal = rowsOwner :=
  P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_user_identity

#check P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_user_identity
#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_user_identity

example :
    privateToUserName initialsInternal = initialsOwner :=
  P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_user_identity

#check P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_user_identity
#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_user_identity

example :
    rowsInternal.toString =
      "_private.AuditNonfullBThirteenFiveNineTenthRankBound.0.NonfullBThirteenFiveNineTenthRankBoundAudit.audited_all_rows_checked" :=
  P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_printed_name

#check P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_printed_name
#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_printed_name

example :
    initialsInternal.toString =
      "_private.AuditNonfullBThirteenFiveNineTenthRankBound.0.NonfullBThirteenFiveNineTenthRankBoundAudit.audited_initials" :=
  P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_printed_name

#check P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_printed_name
#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_printed_name

