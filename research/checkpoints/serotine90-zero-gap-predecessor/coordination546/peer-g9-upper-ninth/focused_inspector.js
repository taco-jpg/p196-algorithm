function focusG9UpperAuditNamespaces(i,H){
 const A=i.selected.ActualAudit.text,P=i.selected.PhysicalAudit.text;
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass});
 add("selected_actual_audit_identity_unchanged",H.identity(A).computed_git_blob===i.selected.ActualAudit.git_blob);
 add("actual_does_not_use_scalar_or_state_names",!(/\bNinthUpperProfile\b|\bNinthUpperState\b/.test(A)));
 add("actual_named_ports_namespace_present",/\bNineUpperNinthPorts\b/.test(A)&&A.includes("open P196.Direct196Nongrowth.Earlier000NineUpperNinthPhysical"));
 add("physical_all_new_named_predicate_namespaces_present",P.includes("open P196.Direct196Nongrowth.Earlier000NineUpperNinthPhysical")&&P.includes("open P196.Direct196Nongrowth.Earlier000NineUpperNinthScalar")&&P.includes("open P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar"));
 const oldOpens=i.suppliers.parent_actual_audit.text.split("\n").filter(x=>x.startsWith("open "));
 add("all_old_actual_audit_open_lines_retained",oldOpens.every(x=>A.includes(x)));
 add("all_six_selected_bodies_unchanged",Object.values(i.selected).every(v=>H.identity(v.text).computed_git_blob===v.git_blob));
 return{schema:"p196-g9-upper-ninth-focused-namespace-observer.v1",checks:C,counts:{passed:C.filter(x=>x.pass).length,total:C.length},correction:"The first observer incorrectly required an unused scalar namespace open in the actual audit. That audit names only NineUpperNinthPorts, whose physical namespace is open; NinthUpperProfile and NinthUpperState are fully expanded and absent as identifiers. No source or audit edit.",native_calls:0,parser_calls:0};
}
