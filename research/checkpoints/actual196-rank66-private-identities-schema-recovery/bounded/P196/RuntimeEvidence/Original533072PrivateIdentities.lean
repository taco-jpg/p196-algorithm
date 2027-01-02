import Lean.PrivateName

/-!
Proposed identity-only companion for the original533072 evidence adjudication.
This file is SOURCE_ONLY_UNCOMPILED. It does not import or replay the rank object,
validate process receipts, change the original FAILED status, or admit a provider.
The two owners are the literal private declarations in the original audit source.
-/
namespace P196.RuntimeEvidence.Original533072PrivateIdentities

open Lean

set_option autoImplicit false
set_option Elab.async false

def auditModule : Name :=
  .str .anonymous "AuditNonfullBThirteenFiveNineTenthRankBound"

def rowsOwner : Name :=
  .str (.str .anonymous "NonfullBThirteenFiveNineTenthRankBoundAudit")
    "audited_all_rows_checked"

def initialsOwner : Name :=
  .str (.str .anonymous "NonfullBThirteenFiveNineTenthRankBoundAudit")
    "audited_initials"

def rowsInternal : Name :=
  .str
    (.str
      (.num
        (.str (.str .anonymous "_private")
          "AuditNonfullBThirteenFiveNineTenthRankBound") 0)
      "NonfullBThirteenFiveNineTenthRankBoundAudit")
    "audited_all_rows_checked"

def initialsInternal : Name :=
  .str
    (.str
      (.num
        (.str (.str .anonymous "_private")
          "AuditNonfullBThirteenFiveNineTenthRankBound") 0)
      "NonfullBThirteenFiveNineTenthRankBoundAudit")
    "audited_initials"

theorem rows_exact_private_identity :
    mkPrivateNameCore auditModule rowsOwner = rowsInternal := by
  rfl

theorem initials_exact_private_identity :
    mkPrivateNameCore auditModule initialsOwner = initialsInternal := by
  rfl

theorem rows_exact_user_identity :
    privateToUserName rowsInternal = rowsOwner := by
  rfl

theorem initials_exact_user_identity :
    privateToUserName initialsInternal = initialsOwner := by
  rfl

theorem rows_exact_printed_name :
    rowsInternal.toString =
      "_private.AuditNonfullBThirteenFiveNineTenthRankBound.0.NonfullBThirteenFiveNineTenthRankBoundAudit.audited_all_rows_checked" := by
  decide

theorem initials_exact_printed_name :
    initialsInternal.toString =
      "_private.AuditNonfullBThirteenFiveNineTenthRankBound.0.NonfullBThirteenFiveNineTenthRankBoundAudit.audited_initials" := by
  decide

end P196.RuntimeEvidence.Original533072PrivateIdentities

#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_private_identity
#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_private_identity
#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_user_identity
#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_user_identity
#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_printed_name
#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_printed_name
