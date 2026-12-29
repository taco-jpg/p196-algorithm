"use strict";
function reviewM185(input,H){
 const rows=[];const ck=(name,ok)=>rows.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const by=Object.fromEntries(input.refs.map(r=>[r.id,r]));
 for(const r of input.refs){ck("whole bytes "+r.id,eq(H(r.content),r.pin));const p=input.proofs.find(p=>p.id===r.id);ck("actual origin leaf "+r.id,!!p&&p.proof.leaf.sha===r.pin.git_blob&&p.proof.leaf.size===r.pin.bytes&&p.commit===r.origin.commit&&p.path===r.origin.path);}
 const get=id=>by[id].content,source=get("core/sources/NineThreeSixTwelveReturnFrontier.lean.txt"),audit=get("core/sources/ImportedAudit.lean.txt"),api=JSON.parse(get("binding/API_BINDINGS.json")),inventory=JSON.parse(get("core/TYPE_INVENTORY.json")),binding=JSON.parse(get("binding/ACTUAL_SOURCE_BINDING.json")),deps=JSON.parse(get("core/DEPENDENCIES.json")),helper=JSON.parse(get("core/HELPER_PROVENANCE.json")),donor=get("nine3/source");
 ck("actual source authority",api.source_origin===input.source_commit&&api.audit_origin===input.source_commit&&binding.source_commit===input.source_commit);
 ck("source exact pin",["bytes","sha256","git_blob"].every(k=>api.source[k]===H(source)[k])&&binding.source.git_blob===H(source).git_blob);
 ck("audit exact pin",["bytes","sha256","git_blob"].every(k=>api.audit[k]===H(audit)[k])&&binding.audit.git_blob===H(audit).git_blob);
 ck("source and binding actual parent",input.metadata[input.binding_commit].parents[0].sha===input.source_commit);
 ck("exact two imports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.TwoFiveThirdUpperBound"]));
 ck("only current target imported by audit",eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[api.module]));
 ck("no proof escape",!(/\b(sorry|admit|axiom|native_decide)\b/.test(source)));
 ck("strict elaboration options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&audit.includes("set_option autoImplicit false"));
 const ds=[...source.matchAll(/^(?:private )?(?:theorem|def)\s+(\w+)/gm)];
 ck("all 29 declaration headers",ds.length===29);
 ck("two public endpoints",ds.filter(x=>x[0].startsWith("theorem ")).length===2&&api.endpoints.length===2);
 ck("numeric imported type count",api.explicit_imported_types===2&&api.full_type_count===2&&(audit.match(/^example\b/gm)||[]).length===2);
 for(const h of helper.literal_complete_declarations){const literal=donor.slice(h.start,h.end);ck("complete literal helper "+h.name,source.includes(literal)&&["bytes","sha256","git_blob"].every(k=>H(literal)[k]===h[k]));}
 ck("exact donor count",helper.literal_complete_declarations.length===18&&helper.new_private_declarations===9&&helper.new_public_declarations===2);
 const examples=[...audit.matchAll(/^example\b/gm)],args=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 const rawMap={},auditMap={};
 api.endpoints.forEach((endpoint,index)=>{
   const name=endpoint.slice(endpoint.lastIndexOf(".")+1),a=source.indexOf("theorem "+name)+"theorem ".length+name.length,b=source.indexOf(":= by",a),raw=source.slice(a,b);
   const aa=examples[index].index+examples[index][0].length,ab=audit.indexOf(":=",aa),araw=audit.slice(aa,ab);rawMap[endpoint]=raw;auditMap[endpoint]=araw;
   ck("complete expanded audit equals source "+name,raw===araw);
   for(const [key,want]of [["raw_public_types",raw],["raw_expanded_types",araw],["full_public_types",raw.trim()],["full_expanded_types",araw.trim()]]){ck("API "+key+" "+name,api[key][endpoint]===want);ck("inventory "+key+" "+name,inventory[key][endpoint]===want);}
   ck("all nine ordered callers "+name,eq(api.argument_order[endpoint],args)&&api.explicit_argument_counts[endpoint]===9&&eq(api.calls[endpoint].args,args)&&audit.includes("exact "+endpoint+" "+args.join(" ")));
   ck("all public source/audit axiom commands "+name,source.includes("#print axioms "+endpoint)&&audit.includes("#print axioms "+endpoint));
   ck("explicit canonical supplied row and width gate "+name,raw.includes("(hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)"));
   ck("full current width join "+name,raw.includes("∀ i : Nat, i < W →"));
 });
 const third=JSON.parse(get("upper/api")),genuine=JSON.parse(get("upper/genuine")),upperName=third.endpoints[0];
 ck("exact selected upper API and seven callers",eq(deps.selected_supplier.full_api,third)&&third.explicit_argument_counts[upperName]===7);
 ck("upper source whole pin",third.source.git_blob===H(get("upper/source")).git_blob);
 ck("upper audit whole pin",third.audit.git_blob===H(get("upper/audit")).git_blob);
 ck("supplier review stays native pending",genuine.status==="SOURCE_API_PASS_NATIVE_PENDING"&&genuine.native_acceptance===false&&genuine.source_commit===third.source_origin);
 ck("same actual upper-bound caller",source.includes("TwoFiveThirdUpperBound.actual196_two_five_third_le_thirteen\n        (k-1) L p hp hL5 hp0 hp1"));
 ck("width equality before upper bound",source.indexOf("have hLW : L = W")<source.indexOf("have hupper :=")&&source.includes("have hL5 : 5 ≤ L := by omega"));
 ck("NG intermediate exact contradictory third",source.includes("p 0 = 2 ∧ p 1 = 5 ∧ p 2 = 16"));
 ck("growing fourth retains exceptional nine",source.includes("x = 9 ∧ v = 0 ∧ w = 1 ∧ t = 1 ∧ (x+v)/10 = 0"));
 ck("all width cases4through8 explicit",source.includes("L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8"));
 ck("four carry-overlap constraints retained",source.includes("(hl2 : carry p 2 = u) (hl3 : carry p 3 = 0)")&&source.includes("(hh3 : carry p (L-3) = 1) (hh4 : carry p (L-4) = 1)"));
 const first=rawMap[api.endpoints[0]],last=rawMap[api.endpoints[1]];
 ck("first endpoint10width13clock",first.includes("10 ≤ W ∧ 13 ≤ k ∧ k-1 < k"));
 ck("return endpoint10width14clock",last.includes("10 ≤ W ∧ 14 ≤ k ∧ k-1 < k ∧ (k-1)-1 < k-1"));
 ck("two distinct exact actual clocks",last.includes("Canonical (orbit 196 (k-1)) p W")&&last.includes("Canonical (orbit 196 ((k-1)-1)) r L"));
 ck("NG/G width relation exact",last.includes("carry (columnSum p W) W = 0 ∧ nextWidth (columnSum p W) W = W")&&last.includes("9 ≤ L ∧ L+1 = W ∧ L = W-1"));
 ck("two complete joins retained",(last.match(/∀ i : Nat, i < W →/g)||[]).length===2);
 ck("both terminal u choices retained",first.includes("∃ L u : Nat")&&first.includes("u ≤ 1")&&first.includes("[13,7+9*u,5,9]")&&last.includes("[13,7+9*u,5,9]"));
 ck("four full correlated carry vectors",["[0,0,1,1,1]","[0,1,1,1,1]","[0,1,u,0,0]","[1,u,0,1,1]"].every(x=>last.includes(x)));
 ck("NG generic calls retain four Nat inputs",source.includes("ng_zero_zero _ 4 _ _")&&source.includes("ng_zero_zero _ 11 _ _")&&source.includes("ng_zero_zero _ 9 _ _"));
 ck("full first theorem used at predecessor clock",source.includes("actual196_four_eleven_twelve_fifteen_growing_incoming (k-1) W p hp hW hp0 hp1 hp2 hp3"));
 ck("actual predecessor clock improves lower bound",source.includes("have hk14 := clock_from_previous_thirteen k hprevious13"));
 ck("disclosed V1 consultation",helper.consultations.length===1&&helper.consultations[0].independent_approval===false);
 ck("saved diagnostic not proof authority",JSON.parse(get("core/diagnostics/RESULT.json")).result.counterexamples.length===0&&JSON.parse(get("core/diagnostics/RESULT.json")).native_proof===false);
 return {schema:"p196-root95-m185-current-source-review-checks-v1",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows,raw_public_types:rawMap,raw_expanded_types:auditMap,full_public_types:Object.fromEntries(Object.entries(rawMap).map(([k,v])=>[k,v.trim()])),full_expanded_types:Object.fromEntries(Object.entries(auditMap).map(([k,v])=>[k,v.trim()])),qualification:"Whole current source/API review only. No old proof, scalar, author suite, Lean process or parser invoked."};
}
module.exports={reviewM185};
