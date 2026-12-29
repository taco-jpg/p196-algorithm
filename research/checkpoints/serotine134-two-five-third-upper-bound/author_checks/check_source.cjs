"use strict";
const { H } = require("./hash_runtime.cjs");
function eq(a,b) { return JSON.stringify(a)===JSON.stringify(b); }
function decl(text,name) {
  const re=new RegExp("^(?:private )?(?:def|theorem) "+name+"\\b","m"),m=re.exec(text);
  if(!m) throw new Error("missing declaration "+name);
  const rest=text.slice(m.index),next=/\n(?:private )?(?:def|theorem) \w+\b|\n\/--|\nend P196\./.exec(rest.slice(1));
  return (next?rest.slice(0,next.index+1):rest).trimEnd();
}
function rawType(text,name) {
  const m=new RegExp("^theorem "+name+"\\b","m").exec(text);
  if(!m)throw new Error("public theorem missing");
  const start=m.index+m[0].length,stop=text.indexOf(":= by",start);
  if(stop<0)throw new Error("public body missing");
  return text.slice(start,stop);
}
function checkSource(I) {
  const checks=[];function check(name,pass,detail){checks.push({name,pass:!!pass,...(detail?{detail}: {})});}
  const id=I.identity,F=I.files,source=F["sources/TwoFiveThirdUpperBound.lean.txt"],audit=F["sources/ImportedAudit.lean.txt"];
  const api=JSON.parse(F["API_BINDINGS.json"]),binding=JSON.parse(F["ACTUAL_SOURCE_BINDING.json"]),prov=JSON.parse(F["PROVENANCE.json"]),deps=JSON.parse(F["DEPENDENCY_BINDINGS.json"]),status=JSON.parse(F["STATUS.json"]),scope=JSON.parse(F["DEDUP_AND_SCOPE.json"]);
  const local="actual196_two_five_third_le_thirteen",ep=id.module+"."+local,args=["k","W","d","hcanon","hW","h0","h1"];
  check("fixed module",id.module==="P196.Actual196NongrowthAdjacency.TwoFiveThirdUpperBound");
  check("fixed source core",id.source_commit==="b2a33c833001024d73ed3b51118825250b59c345");
  check("fixed binding",id.binding_commit==="3cebc9caf2c3825e951b8ec5fdda47f271c7ca47");
  check("source exact pin",eq(H(source),{bytes:9595,sha256:"9e41a05fae886d89f64c85808c20c61e88f9e1c2b30339ebd9d48f417fa7ad0b",git_blob:"09cb995b36330666cf1c14926e67ba3ce57e9029"}));
  check("audit exact pin",eq(H(audit),{bytes:654,sha256:"3ebca752d905b1a378975e80a808a12a41263956640ba20d45c5f40b10f72522",git_blob:"68675a5e35a8b667ada3c5981e6210bab27f12d5"}));
  check("one direct accepted import",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
  check("audit imports current module",eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[id.module]));
  check("source namespace",source.includes("namespace "+id.module+"\n")&&source.includes("\nend "+id.module+"\n"));
  check("fifteen declarations",[...source.matchAll(/^(?:private )?(?:def|theorem) \w+\b/gm)].length===15);
  check("one public declaration",eq([...source.matchAll(/^theorem (\w+)\b/gm)].map(m=>m[1]),[local]));
  check("one audit example",[...audit.matchAll(/^example\b/gm)].length===1);
  const raw=rawType(source,local),araw=audit.slice(audit.indexOf("example")+7,audit.indexOf(":= by",audit.indexOf("example")));
  check("exact audit raw type",raw===araw);
  check("raw type size and hash",eq(H(raw),{bytes:180,sha256:"ab878174cc9dd69a707781476dd6a8823e90e3a4573c0a2d1615c5cb419abeb2",git_blob:"67803dbeb91ac3bc2adf14f6ab214fee1d45df22"}));
  for(const key of ["full_public_types","full_expanded_types"])check(key+" exact",eq(api[key],{[ep]:raw.trim()}));
  for(const key of ["raw_public_types","raw_expanded_types"])check(key+" exact",eq(api[key],{[ep]:raw}));
  check("endpoint list",eq(api.endpoints,[ep]));
  check("seven explicit arguments",eq(api.argument_order,{[ep]:args})&&eq(api.explicit_argument_counts,{[ep]:7}));
  check("exact audit caller",audit.includes("  exact "+ep+" "+args.join(" ")+"\n"));
  check("numeric imported type count",api.explicit_imported_types===1&&api.full_type_count===1);
  check("source print command",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[ep]));
  check("audit print command",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[ep]));
  check("source origin string",api.source_origin===id.source_commit&&typeof api.source_origin==="string");
  check("audit origin string",api.audit_origin===id.source_commit&&typeof api.audit_origin==="string");
  for(const [role,text,path]of [["source",source,"sources/TwoFiveThirdUpperBound.lean.txt"],["audit",audit,"sources/ImportedAudit.lean.txt"]]){
    check(role+" full path",api[role].path===id.prefix+"/"+path);
    const {path:unused,...pin}=api[role];check(role+" API pin",eq(pin,H(text)));
  }
  check("no fourth-column premise",!raw.includes(" 3")&&!raw.includes("h3")&&raw.includes("(hW : 5 ≤ W)")&&raw.includes("columnSum d W 2 ≤ 13"));
  check("no deferred proof or admission shortcuts",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source));
  check("no by_contra",!/\bby_contra\b/.test(source));
  check("standard strict options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)&&audit.includes(x)));
  check("source-only header",source.includes("SOURCE_ONLY_UNCOMPILED"));
  check("source-only status",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_acceptance==="PENDING"&&status.independent_review==="PENDING");
  check("no execution counters",["original_requests","archive_requests","parser_invocations","native_invocations","old_proof_replays","new_scalar_enumerations"].every(k=>status[k]===0));
  check("excluded from fixed cohort",status.runtime_cohort_member===false);
  check("literal donor count",prov.literal_private_donor.declarations.length===12);
  check("donor actual full source pin",eq(H(I.refs.donor.text),I.refs.donor.pin));
  for(const d of prov.literal_private_donor.declarations){
    const b=decl(source,d.name),old=decl(I.refs.donor.text,d.name);
    check("literal donor "+d.name,b===old);
    check("donor block pin "+d.name,eq(H(b),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}));
  }
  check("new private declarations",eq(prov.new_private_declarations,["growing_two_five_second_scalar","growing_two_five_third_le_thirteen"]));
  check("new public declaration",eq(prov.new_public_declarations,[local]));
  check("Root consultation disclosed",prov.root_consultation.includes("Root")&&prov.root_consultation.includes("preliminary")&&prov.root_consultation.includes("independent review"));
  check("no modified supplier source",prov.source_changes_to_other_modules===0);
  const scalar=decl(source,"growing_two_five_second_scalar"),grow=decl(source,"growing_two_five_third_le_thirteen"),pub=decl(source,local);
  check("new scalar exact hypotheses",scalar.includes("(x a b : Nat)")&&scalar.includes("(_hback : a = (x+b)/10)")&&scalar.includes("(_hemit : 5 = (x+1)%10+(11+a)%10)")&&scalar.includes("x = 3+9*a"));
  check("scalar cases explicit parameter",scalar.includes("have ha01 : a = 0 ∨ a = 1")&&scalar.includes("rcases ha01 with rfl | rfl"));
  check("growing head eleven",grow.includes("change p 0 = 11 at hp0"));
  check("growing third both remainders",grow.includes("(p 2+carry p 2)%10+(p 1+b)%10"));
  check("delayed remainder bound four",grow.includes("have hright : (3+9*a+b)%10 ≤ 4"));
  check("local carry cases use named equalities",grow.includes("rcases ha01 with ha0 | ha1")&&grow.includes("rw [ha0]")&&grow.includes("rw [ha1]"));
  check("same actual predecessor extracted",pub.includes("obtain ⟨p,L,hp,hpa,hL,_hpnext,hpjoin⟩")&&pub.includes("actual_predecessor k W d hk hcanon hW"));
  check("both incoming alternatives",pub.includes("by_cases hng : carry (columnSum p L) L = 0")&&pub.includes("have hg : carry (columnSum p L) L = 1"));
  check("nongrowing exact leading prefix",pub.includes("change columnSum p L 0 = 1 at hp0")&&pub.includes("change columnSum p L 1 = 2 at hp1"));
  check("nongrowing third carries",pub.includes("change carry (columnSum p L) 2 = 0 at hl2")&&pub.includes("change carry (columnSum p L) (L-2) = 1 at hh2"));
  check("accepted supplier SAME clock and witness",pub.includes("Actual196OuterOneGlobal.actual196_outer_one_tail (k-1) p L hp hp0"));
  check("accepted projection exact",pub.includes("have hp2bound := (htail.2.2.2 hpositive).2"));
  check("third cell uses exact current column join",pub.includes("ng_cell (columnSum p L) L 2 0 1 (columnSum d W 2)")&&pub.includes("(hpjoin 2 (by omega))"));
  check("growing bound joins exact current third",pub.includes("rw [hpjoin 2 (by omega)] at hbound"));
  check("width premise passed explicitly",pub.includes("(Nat.le_trans (by decide : 3 ≤ 4) hL)"));
  const union=JSON.parse(I.refs.union.text),outer=union.providers.find(x=>x.module===deps.direct_imports[0]),image=union.providers.find(x=>x.module==="P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage");
  check("current selected context138",union.provider_count===138&&union.providers.length===138);
  check("direct accepted supplier row exact",eq(outer,deps.direct_accepted_supplier));
  check("transitive accepted image supplier row exact",eq(image,deps.transitive_accepted_image_supplier));
  check("accepted outer source actual pin",eq(H(I.refs.outer.text),{bytes:outer.source.bytes,sha256:outer.source.sha256,git_blob:outer.source.git_blob}));
  check("accepted image source actual pin",eq(H(I.refs.image.text),{bytes:image.source.bytes,sha256:image.source.sha256,git_blob:image.source.git_blob}));
  check("direct supplier imports image",I.refs.outer.text.startsWith("import "+image.module+"\n"));
  const ot=rawType(I.refs.outer.text,"actual196_outer_one_tail");
  check("supplier complete raw type exact",deps.used_endpoint.raw_type===ot);
  check("supplier argument order",eq(deps.used_endpoint.argument_order,["t","d","W","hc","hzero"]));
  check("supplier has no width premise",deps.used_endpoint.required_width_premise===null&&!ot.includes("hW"));
  check("supplier projection upper bound",ot.includes("columnSum d W 2 ≤ columnSum d W 1 + 9"));
  check("selected rows retain existing custody",outer.restoration==="old6"&&image.restoration==="old6"&&outer.acceptance_kind==="PREVIOUSLY_INTAKEN_ORIGINAL_STANDALONE_RECORD");
  const accepted=JSON.parse(I.refs.donor_acceptance.text);
  check("copied utility donor native acceptance matches source",JSON.stringify(accepted.accepted).includes(I.refs.donor.pin.sha256)&&JSON.stringify(accepted.accepted).includes("TenFourSixteenNineReturnFrontier"));
  check("copied utility donor not imported",!source.startsWith("import P196.Actual196NongrowthAdjacency.TenFourSixteenNineReturnFrontier"));
  for(const r of I.ordinary_references){
    check("whole ordinary input "+r.label,eq(H(r.text),r.pin));
    check("actual immutable input origin "+r.label,/^[0-9a-f]{40}$/.test(r.origin.commit)&&typeof r.origin.path==="string"&&r.origin.path.length>0);
  }
  check("ordinary input count16",I.ordinary_references.length===16);
  const sm=JSON.parse(I.metadata.source_commit),bm=JSON.parse(I.metadata.binding_commit);
  check("actual source commit and parent",sm.sha===id.source_commit&&sm.tree.sha===id.source_tree&&sm.parents.length===1&&sm.parents[0].sha===id.parent);
  check("actual additive binding commit",bm.sha===id.binding_commit&&bm.tree.sha===id.binding_tree&&bm.parents.length===1&&bm.parents[0].sha===id.source_commit);
  check("binding aliases exact",binding.source_origin===id.source_commit&&binding.audit_origin===id.source_commit&&binding.source_commit===id.source_commit);
  check("binding source and audit exact",eq(binding.source,api.source)&&eq(binding.audit,api.audit));
  for(const k of ["full_public_types","raw_public_types","full_expanded_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("binding "+k+" literal",eq(binding[k],api[k]));
  check("binding API whole pin",eq(binding.current_api_pin,H(F["API_BINDINGS.json"])));
  check("claim scope preserved",I.observations.owned_claim.includes("TwoFiveThirdUpperBound")&&scope.issue505.owned_anchor===8154672475);
  check("claim complete returned text pin",eq(H(I.observations.owned_claim),scope.issue505.claim_response_pin));
  check("dedup no exhaustive absence claim",scope.qualification.includes("no exhaustive repository absence"));
  for(const [obs,idx]of [["code_exact",0],["code_module",1],["issues_exact",2],["issues_module",3]])check("dedup recorded response "+obs,eq(H(I.observations[obs]),scope.searches[idx].response_pin)&&JSON.parse(I.observations[obs]).total_count===scope.searches[idx].result_count);
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-two-five-third-source-checks-v1",status:failed.length?"FAIL":"SOURCE_AUTHOR_CHECKS_PASS_NATIVE_PENDING",total:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,qualification:"Bounded fresh source/API/provenance checks. These checks do not evaluate Lean, a numerical orbit suffix, a scalar census, a prior proof suite, or any runtime/receiver/parser."};
}
module.exports={checkSource};
