"use strict";
const {H}=require("./hash_runtime.cjs");
function decl(s,name){if(!/^[A-Za-z0-9_]+$/.test(name))throw Error("Invalid declaration identifier");const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(s);if(!m)throw Error("missing "+name);const rest=s.slice(m.index),n=/\n(?:(?:private )?(?:theorem|def) |\/--|#print|end )/.exec(rest);return(n?rest.slice(0,n.index):rest).trim();}
function check(I){
const checks=[],ok=(id,v)=>checks.push({id,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),get=id=>I.refs[id].content,J=id=>JSON.parse(get(id));
for(const [id,r]of Object.entries(I.refs)){const h=H(r.content);ok("whole:"+id,h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob);ok("immutable-origin:"+id,/^[a-f0-9]{40}$/.test(r.commit)&&!!r.path&&!r.path.includes(".."));}
const old=get("oldSource"),s=get("source"),a=get("audit"),f=J("frame"),api=J("api"),b=J("binding"),g=J("priorGenuine"),name=f.changed_private_declaration;
ok("measured-scalar-name",name==="one_six_fourteen_reflected_remainder");
ok("exact-before",decl(old,name)===f.before);ok("exact-after",decl(s,name)===f.after);
ok("one-forward-frame",old.split(f.before).length===2&&old.replace(f.before,f.after)===s);
ok("one-inverse-frame",s.split(f.after).length===2&&s.replace(f.after,f.before)===old);
ok("exact249-byte-change",H(s).bytes-H(old).bytes===249&&f.byte_delta===249);
const names=v=>[...v.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),beforeNames=names(old),afterNames=names(s);
ok("all40-declaration-names",beforeNames.length===40&&eq(beforeNames,afterNames));
for(const n of beforeNames){const x=decl(old,n),y=decl(s,n);ok("literal-header:"+n,x.slice(0,x.indexOf(":="))===y.slice(0,y.indexOf(":=")));if(n!==name)ok("literal-other-declaration:"+n,x===y);}
ok("only-measured-body-changed",beforeNames.filter(n=>decl(old,n)!==decl(s,n)).length===1);
for(const bit of ["a","b","c"]){ok("bounded-"+bit+"-cases",f.after.includes("have h"+bit+"Cases : "+bit+" = 0 ∨ "+bit+" = 1 := by omega"));ok("explicit-"+bit+"-substitution",f.after.includes("rcases h"+bit+"Cases with rfl | rfl"));}
ok("all-eight-leaves-use-omega",f.after.endsWith("rcases hcCases with rfl | rfl <;> omega"));
ok("actual-failed-stage",f.measurement.run_id===52385031878&&f.measurement.job_id===162034972129&&f.measurement.attempt===1&&f.measurement.stage==="02-compile"&&f.measurement.source_line===391&&f.measurement.accepted===false);
ok("original-audit-exact",H(a).git_blob===f.original_audit.git_blob&&H(a).sha256===f.original_audit.sha256&&H(a).bytes===f.original_audit.bytes);
ok("same-five-endpoints",api.endpoints.length===5&&api.explicit_imported_types===5&&eq(api.endpoints,g.endpoints));
const examples=[...a.matchAll(/^example([\s\S]*?) :=\s+(\S+)\s+([\s\S]*?)(?=\n\n|\n#print|$)/gm)];
ok("five-imported-examples",examples.length===5);
for(const ep of api.endpoints){
const short=ep.slice(api.module.length+1),d=decl(s,short),raw=d.slice(("theorem "+short).length,d.indexOf(":= by")),example=examples.find(m=>m[2]===ep),rawAudit=example?example[1]+" ":null;
ok("unchanged-entire-public-proof:"+short,d===decl(old,short));
ok("raw-public:"+short,raw===api.raw_public_types[ep]&&raw===g.raw_public_types[ep]);
ok("raw-audit:"+short,rawAudit===api.raw_expanded_types[ep]&&rawAudit===g.raw_expanded_types[ep]);
ok("trimmed-types:"+short,raw.trim()===api.full_public_types[ep]&&rawAudit?.trim()===api.full_expanded_types[ep]);
ok("caller-vector:"+short,example&&eq(example[3].trim().split(/\s+/),api.argument_order[ep])&&api.explicit_argument_counts[ep]===api.argument_order[ep].length);
ok("source-and-audit-axioms:"+short,s.includes("#print axioms "+ep)&&a.includes("#print axioms "+ep));
}
for(const k of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"])ok("binding-full-map:"+k,eq(api[k],b[k]));
ok("same-old-lean-imports",eq(s.match(/^import .*$/gm),old.match(/^import .*$/gm)));
ok("strict-elaboration",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
ok("no-unverified-proof-token",!/\b(sorry|admit|axiom|unsafe|opaque|native_decide|run_tac|by_contra)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
ok("new-source-origin",api.source_origin===I.actual.core.sha&&b.reviewed_commit===I.actual.core.sha);
ok("unchanged-original-audit-origin",api.audit_origin===f.original_audit.commit);
ok("actual-core-parent-tree",b.core_tree===I.actual.core.tree.sha&&b.core_parent===I.actual.core.parents[0].sha&&I.actual.core.parents.length===1);
ok("actual-core-prefix",b.core_subtree===I.actual.source_path.leaf.sha&&I.actual.source_path.chain[0].tree===I.actual.core.tree.sha);
ok("actual-binding-parent",I.actual.binding.parents.length===1&&I.actual.binding.parents[0].sha===I.actual.core.sha);
ok("source-pin",H(s).git_blob===api.source.git_blob&&H(s).bytes===api.source.bytes&&H(s).sha256===api.source.sha256);
ok("native-pending",api.native_acceptance===false&&b.native_acceptance===false&&b.lean_executed===false&&api.status==="SOURCE_ONLY_UNCOMPILED");
ok("new-targeted-diagnostic",f.diagnostics.assignments===152&&f.diagnostics.eligible===5&&f.diagnostics.cases.length===5&&f.diagnostics.failures.length===0&&f.diagnostics.lean_verification===false);
ok("five-saved-cases",f.diagnostics.cases.every(x=>x.pass&&x.remainder>=8));
ok("general15-does-not-copy-failed-private",!get("general15Source").includes("private theorem "+name));
ok("old-genuine-status-qualified",g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&b.prior_genuine_qualification.includes("pending new Lean"));
ok("new-native-supplier-custody-pending",b.accepted_direct_supplier.native_accepted===true&&b.accepted_direct_supplier.custody_received===false);
return{schema:"p196-measured-high-second-repair-author-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,complete_references:Object.keys(I.refs).length,complete_reference_bytes:Object.values(I.refs).reduce((n,r)=>n+r.bytes,0),native_acceptance:false,old_source_suite_replays:0,diagnostic_replays:0,original_or_parser_replays:0};
}
module.exports={check};
