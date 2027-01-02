function adaptLiteral33EntryFunctions(basis) {
 const get=n=>{const m=new RegExp("^def "+n+"\\(","m").exec(basis);if(!m)throw Error(n);const e=basis.indexOf("\ndef ",m.index+1);return basis.slice(m.index,e<0?basis.length:e).trimEnd()+"\n";};
 const rep=(s,a,b)=>{if(s.split(a).length!==2)throw Error("exact replacement "+a.slice(0,100));return s.replace(a,b);};
 const f={};let s=get("build_imported_audit");
 const branch=String.raw`    if target["module"] == TARGET_SPECS[0]["module"]:
        specification = TARGET_SPECS[0]
        if (target["source_identity"] != specification["source"]
                or target["audit_bindings"] != LITERAL_TYPED_AUDIT_BINDINGS
                or target["expected_audit_count"] != 3 or target["expected_imported_audit_count"] != 3
                or target["exact_ordered_audit_names"] != specification["audits"]
                or target["exact_ordered_imported_audit_names"] != specification["imported_audits"]
                or target["imported_api_bindings"] != [] or target["imported_type_check_names"] != []
                or target["imported_audit_source_utf8"] != LITERAL_TYPED_AUDIT_SOURCE
                or target["imported_audit_source_identity"] != LITERAL_TYPED_AUDIT_IDENTITY):
            raise RuntimeError("Exact literal three-contract imported driver differs")
        checked(LITERAL_TYPED_AUDIT_SOURCE.encode(), LITERAL_TYPED_AUDIT_IDENTITY,
                "Literal source-author typed audit driver")
        return LITERAL_TYPED_AUDIT_SOURCE
`;
 s=rep(s,"def build_imported_audit(target):\n","def build_imported_audit(target):\n"+branch);f.build_imported_audit=s;
 s=get("preflight");
 for(const[a,b]of[
 ["ONE_FRESH_STAGE33_SUPPORT_REPAIR_EXACT_TWENTY_SIX_ACCEPTED_COPIES_NO_REPLAY","ONE_FRESH_LITERAL_STAGE33_EXACT_FOUR_ACCEPTED_COPIES_NO_REPLAY"],
 ["Exact one-source Support67ca source catalog","Exact one-source literal196 stage33 catalog"],
 ["Exact twenty-six original qualified copy catalog","Exact four original qualified copy catalog"],
 ["Exactly one fresh reviewed Support67ca source is selected","Exactly one fresh reviewed literal196 stage33 source is selected"],
 ['target["exact_ordered_imported_audit_names"] != specification["audits"]','target["exact_ordered_imported_audit_names"] != specification["imported_audits"]'],
 ['CATALOG["audit_vector"] != [6]','CATALOG["audit_vector"] != [3]'],
 ["Exact empty selected graph or six-audit ordering differs","Exact empty selected graph or three-audit ordering differs"],
 ['"targets": 1, "inline_audits": 6, "imported_audits": 6','"targets": 1, "inline_audits": 3, "imported_audits": 3'],
 ['"accepted": 12, "owned_PASS": 14','"accepted": 2, "owned_PASS": 2']
 ])s=rep(s,a,b);
 f.preflight=s;
 s=get("preserve_initial_context");s=rep(s,"EXACT_GENERIC_TWO_ORIGINAL_FULL_PASS_COPY_ONLY_REFERENCE","EXACT_LITERAL_STAGE33_FOUR_ORIGINAL_COPY_ONLY_REFERENCE");s=rep(s,'"accepted_providers": 0, "original_FULL_PASS_providers": 2','"accepted_providers": 2, "original_FULL_PASS_providers": 2');f.preserve_initial_context=s;
 s=get("await_root_bindings");s=rep(s,"len(INITIAL_PROVIDER_MODULES) != 26","len(INITIAL_PROVIDER_MODULES) != 4");f.await_root_bindings=s;
 s=get("upload_package");s=rep(s,'"original196-stage33-machine-repair-four-continuations-current23-artifact-only-"','"original196-stage33-literal-entry-one-source-current4-artifact-only-"');f.upload_package=s;
 return f;
}
