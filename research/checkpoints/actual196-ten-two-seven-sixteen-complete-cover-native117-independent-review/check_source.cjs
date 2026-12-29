"use strict";
function run(input,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass});
 const R=input.refs,C=input.config,F=p=>R[p].text,J=p=>JSON.parse(F(p)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [id,r]of Object.entries(R)){
  ck("whole-reference-pin:"+id,eq(H(r.text),r.pin));
  ck("ordinary-reference-origin:"+id,/^[0-9a-f]{40}$/.test(r.origin.commit)&&r.origin.path.startsWith("research/checkpoints/"));
 }
 const src=F("sources/TenTwoSevenSixteenIncomingCover.lean.txt"),aud=F("sources/ImportedAudit.lean.txt"),api=J("API_BINDINGS.json"),don=J("DONOR_INPUTS.json"),prov=J("HELPER_PROVENANCE.json"),deps=J("DEPENDENCY_BINDINGS.json");
 ck("source-identity",input.actual_source.sha===C.source&&input.actual_binding.sha===C.binding&&input.actual_binding.parents.length===1&&input.actual_binding.parents[0].sha===C.source);
 ck("final-prefix-identity",input.actual_prefix_tree.sha===C.subtree&&!input.actual_prefix_tree.truncated);
 ck("source-origin-whole",src===F("actual-source-origin/sources/TenTwoSevenSixteenIncomingCover.lean.txt"));
 ck("audit-origin-whole",aud===F("actual-source-origin/sources/ImportedAudit.lean.txt"));
 ck("source-pin",H(src).bytes===20357&&H(src).git_blob==="a5510d03bf092ca47f89a6550dbae56d67d9a5bf");
 ck("audit-pin",H(aud).bytes===4523&&H(aud).git_blob==="a874181aafb65b6d34ad1fe70615e800ffc8021f");
 for(const p of input.actual_prefix_tree.tree.filter(x=>x.type==="blob"))ck("actual-leaf:"+p.path,R[p.path]&&R[p.path].pin.git_blob===p.sha&&R[p.path].pin.bytes===p.size);
 ck("two-public-endpoints",api.endpoints.length===2&&api.explicit_imported_types===2&&api.full_type_count===2);
 ck("strict-origin-strings",api.source_origin===C.source&&api.audit_origin===C.source);
 const examples=[...aud.matchAll(/^example\b/gm)].map(m=>aud.slice(m.index+7,aud.indexOf(":=",m.index+7)));
 for(let i=0;i<api.endpoints.length;i++){
  const ep=api.endpoints[i],n=ep.split(".").at(-1),start=src.indexOf("\ntheorem "+n),at=start+9+n.length,raw=src.slice(at,src.indexOf(":=",at)),args=api.argument_order[ep];
  ck("source-type:"+ep,start>=0&&raw===api.raw_public_types[ep]);
  ck("audit-type:"+ep,examples[i]===raw&&api.raw_expanded_types[ep]===raw);
  ck("full-maps:"+ep,api.full_public_types[ep]===raw.trim()&&api.full_expanded_types[ep]===raw.trim());
  ck("type-bytes:"+ep,H(raw).bytes===[2223,1531][i]);
  ck("callers:"+ep,args.length===[10,11][i]&&api.explicit_argument_counts[ep]===args.length&&aud.includes("exact "+ep+" "+args.join(" ")));
  ck("axiom-print:"+ep,src.includes("#print axioms "+ep)&&aud.includes("#print axioms "+ep));
 }
 ck("guarded-type-literal",api.raw_public_types[api.endpoints[1]]===don.old_raw_type);
 ck("donor-source-pin",eq(H(don.donor),{bytes:deps.literal_donor.source.bytes,sha256:deps.literal_donor.source.sha256,git_blob:deps.literal_donor.source.git_blob}));
 ck("accepted-five-source-pin",H(don.five_source).bytes===6915&&H(don.five_source).git_blob==="48dff291679457e75a17e1cfec070034b66894c2");
 ck("17-literal-donors",prov.literal_count===17&&prov.literal_complete_declarations.length===17);
 for(const d of prov.literal_complete_declarations){
  const body=don.donor.slice(d.start,d.end);
  ck("literal-donor:"+d.name,src.includes(body)&&eq(H(body),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}));
 }
 ck("exact-two-imports",eq(src.match(/^import .*$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Direct196Nongrowth.FiveSmallIncoming"])&&deps.unaccepted_imports.length===0);
 ck("twenty-declarations",[...src.matchAll(/^(?:private )?(?:def|theorem) \w+/gm)].length===20);
 const clean=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no-source-placeholders",!/\b(?:sorry|admit|axiom)\b/.test(clean)&&!/\bset_option\s+(?:linter|warningAsError)/.test(clean));
 ck("actual-growing-emission-index",src.includes("(p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10"));
 ck("adjacent-alias-definition",src.includes("let u := carry p (L-2)"));
 ck("known-previous-high-carry",src.includes("have hh1 : carry p (L-1) = 1 := by omega"));
 ck("rejected-change-window",src.includes("rw [h1,hp0,hl1] at he1\n  change 2 = (p 1+0)%10+(9+u)%10 at he1"));
 ck("unsupported-u-one-window",src.includes("have hu1 : u = 1 := by omega"));
 ck("public-growing-branch-restricts-third13",api.raw_public_types[api.endpoints[0]].includes("[9,12,13]")&&!api.raw_public_types[api.endpoints[0]].includes("[9,12,4"));
 ck("saved-diagnostic-has-same-index-assumption",F("diagnostics/new_growing_cells.cjs").includes("x%10+(9+u)%10!==2"));
 ck("saved-diagnostic-attributed-only",J("diagnostics/NEW_GROWING_CELLS.json").assignments===114&&J("diagnostics/NEW_GROWING_CELLS.json").eligible===3);
 const failures=checks.filter(x=>!x.pass);
 return{schema:"native117-tentwo-current-objection-source-checks-v1",status:"OBJECTION_EVIDENCE_VERIFIED_SOURCE_NOT_APPROVED",checks_passed:checks.length-failures.length,checks_failed:failures.length,failures,checks,source_defects:1,source_approval:false,qualification:"These checks authenticate the current objection, exact types and untouched donors. They are not a proof of the rejected theorem, and no author scalar or native suite was executed.",execution:{author_suite:0,scalar_suite:0,new_scalar_census:0,lean:0,original:0,parser:0,archive:0,opaque:0,ref:0}};
}
module.exports={run};
