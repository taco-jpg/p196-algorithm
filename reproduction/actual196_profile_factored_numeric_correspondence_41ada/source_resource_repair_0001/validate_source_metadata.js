function validateResourceRepair(F,O,H){
const checks=[],need=(v,m)=>{checks.push({check:m,pass:!!v});if(!v)throw Error(m);};
const sourcePath="lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileFactoredNumericCorrespondence.lean.txt";
const old=O[sourcePath],now=F[sourcePath],D=JSON.parse(F["source_derivation.json"]),I=JSON.parse(F["dependency_inventory.json"]),P=JSON.parse(F["endpoint_plan.json"]),oldI=JSON.parse(F["reference/original_import_inventory.json"]),oldP=JSON.parse(F["reference/original_endpoint_plan.json"]),R=JSON.parse(F["source_record.json"]),A=JSON.parse(F["resource_assessment.json"]),failure=JSON.parse(F["reference/original_failure_verification.json"]);
for(const [raw,p,label] of [[old,D.parent,"Original source"],[now,D.derived,"Repaired source"]]){const d=H.describe(raw);for(const k of ["git_blob","sha256","bytes"])need(d[k]===p[k],label+" "+k);}
need(D.operations===2&&D.replacements===2&&D.edits.length===2,"Two precise source changes");
let value=old;const inverses=[];
for(const [i,e] of D.edits.entries()){const found=[];for(let at=0;;){at=value.indexOf(e.before,at);if(at<0)break;found.push(at);at+=e.before.length;}need(JSON.stringify(found)===JSON.stringify(e.original_offsets)&&found.length===1&&e.replacements===1,"Unique operation "+i);value=value.replace(e.before,e.after);for(const at of e.derived_offsets)need(value.slice(at,at+e.after.length)===e.after,"Derived position "+i);inverses.push(e);}
need(value===now,"Exact forward source");
for(const e of inverses.reverse())for(const at of [...e.derived_offsets].reverse()){need(value.slice(at,at+e.after.length)===e.after,"Exact inverse position");value=value.slice(0,at)+e.before+value.slice(at+e.after.length);}
need(value===old,"Full original source restored");
need(now.match(/^import .*$/gm).join("\n")===old.match(/^import .*$/gm).join("\n"),"Exact direct imports");
need(now.match(/^set_option .*$/gm).join("\n")===old.match(/^set_option .*$/gm).join("\n"),"Exact source resource options");
need((now.match(/attribute \[local irreducible\]/g)||[]).length===1,"One local transparency annotation");
need(now.includes("attribute [local irreducible]\n  IncomingProfile.Quotient.Table.targetApplications"),"Exact accepted table transparency target");
need(!now.includes("simp only [lookupKey, h]")&&!now.includes("simpa only [lookupKey, h, Meaning]"),"Concrete-table simplifier calls removed");
need(now.includes("generalize h :\n        IncomingProfile.Quotient.Table.targetApplications (target, letter) = applications"),"Abstract list equality retained");
need(now.includes("exact (IncomingProfile.Quotient.Table.route_singleton_eq\n                z target letter out sources h a b).symm"),"Accepted singleton theorem reused");
const endpoints=P.endpoints.map(x=>x.split(".").at(-1)),statementPins=[];
need(endpoints.length===4&&JSON.stringify(P.endpoints)===JSON.stringify(oldP.endpoints),"Exact four endpoint names");
for(const name of endpoints){function statement(t){const i=t.indexOf("theorem "+name+" "),j=t.indexOf(" := by\n",i);need(i>=0&&j>i,"Statement span "+name);return t.slice(i,j);}const a=statement(old),b=statement(now);need(a===b,"Exact endpoint statement "+name);statementPins.push({name,...H.describe(a)});}
const unchangedDecls=[["def lookupKey","\ndef Meaning"],["def nativeKey","\ndef AgreesWithExisting"],["def AgreesWithExisting","\n/-- The already established"],["def signedLiteral","\ndef signedClause"],["def signedClause","\n/-- Only the finite keys"],["def InterpretsClause","\nprivate theorem negative_literal_iff"],["inductive Row","\ndef Row.valid"],["def Row.valid","\n/-- Exact emitted signs"],["def Row.clause","\nprivate theorem implication_clause"],["theorem existing_numeric_keys_bound","\ndef signedLiteral"],["theorem signed_clause_iff","\n/-- Fixed descriptors"],["private theorem negative_literal_iff","\nprivate theorem bool_false_iff"],["private theorem bool_false_iff","\nprivate theorem interpreted_literal_iff"],["private theorem interpreted_literal_iff","\n/-- Integer signs"],["private theorem implication_clause","\nprivate theorem implication2_clause"],["private theorem implication2_clause","\nprivate theorem reverse_clause"],["private theorem reverse_clause","\nprivate theorem valid_row_holds"],["private theorem valid_row_holds","\n/-- One existing assignment"],["theorem same_witness_factored_numeric_rows","\n#print axioms"]];
const unchanged=unchangedDecls.map(([a,b])=>{const extract=t=>{const i=t.indexOf(a),j=t.indexOf(b,i);need(i>=0&&j>i,"Source declaration span "+a);return t.slice(i,j);};const x=extract(old),y=extract(now);need(x===y,"Unchanged declaration "+a);return{name:a,...H.describe(x)};});
const meaningStart="def Meaning",meaningEnd="  | .last out slot b => last out slot b";
const meaning=t=>{const a=t.indexOf(meaningStart),b=t.indexOf(meaningEnd,a);need(a>=0&&b>a,"Meaning definition span");return t.slice(a,b+meaningEnd.length);};
need(meaning(old)===meaning(now),"Exact same-witness meaning definition");
need(now.match(/^#print axioms .*$/gm).join("\n")===old.match(/^#print axioms .*$/gm).join("\n"),"Exact endpoint audit print order");
need(I.modules.length===87&&I.accepted_dependency_modules===87&&I.prospective_total_module_closure===88,"87 accepted imports/88 target closure");
I.modules.forEach((r,i)=>need(JSON.stringify(r)===JSON.stringify(oldI.modules[i]),"Unchanged accepted dependency "+i+" "+r.module));
need(I.source_sha256===H.sha256(now)&&I.source_bytes===H.describe(now).bytes,"Repaired inventory header");
need(P.source_sha256===H.sha256(now)&&P.source_bytes===H.describe(now).bytes,"Repaired endpoint source header");
need(P.actual_source_review===null&&P.execution_authorized===false,"New source/API review pending");
need(JSON.stringify(P.previous_source_review)===JSON.stringify(oldP.actual_source_review),"Prior source/API review retained");
for(const [path,module] of [["reference/IncomingProfileQuotientTable.lean.txt","P196.FoldedDFAMonitor.NativeEncodingCompleteness.IncomingProfileQuotientTable"],["reference/IncomingProfileQuotient.lean.txt","P196.FoldedDFAMonitor.NativeEncodingCompleteness.IncomingProfileQuotient"]]){const row=I.modules.find(x=>x.module===module),pin=H.describe(F[path]);need(row.source_sha256===pin.sha256&&row.source_bytes===pin.bytes&&row.source_git_blob===pin.git_blob,"Exact accepted API reference "+module);}
need(H.sha256(F["reference/original_failure_verification.json"])==="a5c3d2c257078c9dbd75965098d7aaccf7d2482bdc5e4c1d2df94470049033e3","Original Root failure verification");
need(H.sha256(F["reference/original_compiler.log"])==="cf6e327209e0b84b54d21e7f94dee3b0dbcb5dc178deaef11d95b6585d4c47e5"&&F["reference/original_compiler.log"]==="INTERNAL PANIC: out of memory\n","Exact published original compiler failure");
need(failure.source_sha256===H.sha256(old)&&failure.source_bytes===H.describe(old).bytes&&failure.protected_inputs_unchanged===true&&failure.protected_paths===2364,"Original failed source/protection binding");
need(failure.actual_compile_calls===1&&failure.actual_object===null&&failure.official_replays===0,"Original failure preserved without object");
const plan=JSON.parse(F["reference/original_hosted_plan.json"]);
need(A.resource_limits.wall_seconds===plan.first_timeout_seconds&&A.resource_limits.address_space_bytes===plan.address_space_limit_bytes&&A.resource_limits.stack_kib===plan.stack_kib&&A.resource_limits.jobs===1,"Unchanged strict execution limits");
need(A.observed_failure_is_not_line_localized===true&&A.new_resource_measurement===null,"No invented hotspot measurement");
for(const field of ["actual_source_review","actual_compile_receipt","actual_object","actual_official_acceptance","native_enablement"])need(R[field]===null,"Future-null "+field);
need(R.target_compiler_calls===0&&R.old_source_reruns===0&&R.old_proof_replays===0&&R.solver_calls===0&&R.activation_authorized===false,"Source-only operation boundary");
return{schema:"p196-factored-resource-repair-author-metadata-checks-v1",status:"PASS_SOURCE_METADATA_ONLY_UNCOMPILED",checks:checks.length,results:checks,original:H.describe(old),repaired:H.describe(now),exact_inverse:true,source_operations:2,source_substitutions:2,unchanged_endpoint_statements:statementPins,unchanged_other_declarations:unchanged,accepted_dependencies:87,target_closure:88,actual_new_compiler_calls:0,AST_calls:0,subject_calls:0,old_proof_replays:0,original_provider_reads:0};
}
