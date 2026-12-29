"use strict";
function reviewM186(input,H) {
 const checks=[], ck=(name,ok)=>checks.push({name,pass:!!ok}), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const by=Object.fromEntries(input.refs.map(r=>[r.id,r])), get=id=>by[id].content;
 for(const r of input.refs){ck("whole ordinary input "+r.id,eq(H(r.content),r.pin));const p=input.proofs.find(x=>x.id===r.id);ck("actual origin leaf "+r.id,!!p&&p.commit===r.origin.commit&&p.path===r.origin.path&&p.proof.leaf.sha===r.pin.git_blob&&p.proof.leaf.size===r.pin.bytes);}
 const source=get("core/sources/ThirteenSevenFiveNineIncoming.lean.txt"),audit=get("core/sources/ImportedAudit.lean.txt"),api=JSON.parse(get("binding/API_BINDINGS.json")),inv=JSON.parse(get("core/TYPE_INVENTORY.json")),binding=JSON.parse(get("binding/ACTUAL_SOURCE_BINDING.json")),helper=JSON.parse(get("core/HELPER_PROVENANCE.json")),extension=JSON.parse(get("core/TYPE_EXTENSION.json")),parent=get("parent/source"),parentAPI=JSON.parse(get("parent/api")),genuine=JSON.parse(get("parent/genuine")),authority=JSON.parse(get("current/dependency-authority"));
 ck("actual current source authority",api.source_origin===input.source_commit&&api.audit_origin===input.source_commit&&binding.source_commit===input.source_commit);
 ck("literal source pin",["bytes","sha256","git_blob"].every(k=>api.source[k]===H(source)[k]));
 ck("literal audit pin",["bytes","sha256","git_blob"].every(k=>api.audit[k]===H(audit)[k]));
 ck("binding parent is actual source",input.metadata[input.binding_commit].parents[0].sha===input.source_commit);
 ck("exact accepted foundation and pending M185 imports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.NineThreeSixTwelveReturnFrontier"]));
 ck("audit imports only current module",eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[api.module]));
 ck("no proof escape",!(/\b(sorry|admit|axiom|native_decide)\b/.test(source)));
 ck("strict elaboration options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&audit.includes("set_option autoImplicit false"));
 const declarations=[...source.matchAll(/^(?:private )?(?:theorem|def)\s+(\w+)/gm)];
 ck("all twenty declarations",declarations.length===20);
 ck("two public declarations",declarations.filter(x=>x[0].startsWith("theorem ")).length===2&&api.endpoints.length===2);
 ck("two full imported interfaces",api.explicit_imported_types===2&&api.full_type_count===2&&(audit.match(/^example\b/gm)||[]).length===2);
 for(const h of helper.literal_complete_declarations){const literal=parent.slice(h.start,h.end);ck("complete inherited helper "+h.name,source.includes(literal)&&["bytes","sha256","git_blob"].every(k=>H(literal)[k]===h[k]));}
 ck("nine inherited and eleven new declarations",helper.literal_complete_declarations.length===9&&helper.new_private_declarations===9&&helper.new_public_declarations===2);
 const examples=[...audit.matchAll(/^example\b/gm)],rawMap={},auditMap={};
 api.endpoints.forEach((endpoint,index)=>{
   const name=endpoint.slice(endpoint.lastIndexOf(".")+1),a=source.indexOf("theorem "+name)+"theorem ".length+name.length,b=source.indexOf(":= by",a),raw=source.slice(a,b);
   const aa=examples[index].index+examples[index][0].length,ab=audit.indexOf(":=",aa),araw=audit.slice(aa,ab);rawMap[endpoint]=raw;auditMap[endpoint]=araw;
   ck("complete expanded audit equals source "+name,raw===araw);
   for(const [key,want]of [["raw_public_types",raw],["raw_expanded_types",araw],["full_public_types",raw.trim()],["full_expanded_types",araw.trim()]]){ck("API "+key+" "+name,api[key][endpoint]===want);ck("inventory "+key+" "+name,inv[key][endpoint]===want);}
   const args=index===0?["k","W","d","u","hcanon","hW","hu","h0","h1","h2","h3"]:["k","W","d","hcanon","hW","h0","h1","h2","h3"];
   ck("exact ordered callers "+name,eq(api.argument_order[endpoint],args)&&api.explicit_argument_counts[endpoint]===args.length&&eq(api.calls[endpoint].args,args)&&audit.includes("exact "+endpoint+" "+args.join(" ")));
   ck("source and audit axiom commands "+name,source.includes("#print axioms "+endpoint)&&audit.includes("#print axioms "+endpoint));
   ck("actual canonical row and width gate "+name,raw.includes("(hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)"));
 });
 const first=rawMap[api.endpoints[0]],last=rawMap[api.endpoints[1]],old=parentAPI.raw_public_types[extension.parent_endpoint];
 ck("parent source pin is exact",parentAPI.source.git_blob===H(parent).git_blob);
 ck("parent audit pin is exact",parentAPI.audit.git_blob===H(get("parent/audit")).git_blob);
 ck("current parent genuine is final ce6af",by["parent/genuine"].origin.commit==="ce6afc36b251d2cbd89d12570e99c39ec68febe6"&&authority.current_parent_genuine.commit===by["parent/genuine"].origin.commit&&authority.current_parent_genuine.git_blob===H(get("parent/genuine")).git_blob);
 ck("parent review remains native pending",genuine.status==="SOURCE_API_PASS_NATIVE_PENDING"&&genuine.native_acceptance===false&&genuine.source_commit===parentAPI.source_origin);
 ck("complete parent raw type is preserved",last.startsWith(old)&&old===extension.parent_raw_type&&last===extension.new_raw_type);
 ck("only documented full SAME extension appended",last.slice(old.length).trim()===extension.extension);
 ck("parent raw type bytes1792",H(old).bytes===1792);
 ck("complete new type byte lengths",H(first).bytes===1153&&H(last).bytes===2808);
 ck("new third predecessor actual clock",last.includes("Canonical (orbit 196 (((k-1)-1)-1)) s L"));
 ck("all three full pointwise joins",(last.match(/∀ i : Nat, i < W →/g)||[]).length===2&&(last.match(/∀ i : Nat, i < L →/g)||[]).length===1);
 ck("all six complete carry vectors retained",["[0,0,1,1,1]","[0,1,1,1,1]","[0,1,u,0,0]","[1,u,0,1,1]","[0,0,1,1-u,v]","[0,1,1-u,0,u]"].every(x=>last.includes(x)));
 ck("three correlated branches remain",first.includes("v ≤ 1 ∧ u+v ≤ 1")&&first.includes("[6,13+5*u,12-10*u,4+5*v]"));
 ck("generic NgCell arity is complete",source.includes("ng_zero_zero _ 13 _ _"));
 ck("actual first carry closes rejected growth",source.includes("have hl1one : carry p 1 = 1 := by\n      change (p 0+0)/10 = 1\n      rw [hp0]"));
 ck("growth contradiction uses actual admissible head",source.includes("(growing_head p L 13 ha hg h0)"));
 ck("second scalar retains both u bits",source.includes("x = 13+5*u ∧ l = 1 ∧ h = 1-u"));
 ck("third scalar retains exact truncation",source.includes("x = 12-10*u ∧ l = 1-u ∧ h = 0"));
 ck("fourth scalar retains wrap and correlation",source.includes("x = 4+5*l ∧ u+l ≤ 1 ∧ h = u"));
 ck("exact widths4through7 covered",source.includes("L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7"));
 ck("width7 same index explicit",source.includes("change carry p 3 = u at hh4"));
 ck("width8 common carry explicit",source.includes("have hvu : v = u := by\n      simpa only [v,h8,Nat.reduceSub] using hh4"));
 ck("public width8 restriction retained",first.includes("(W = 8 → u = 0 ∧ v = 0)")&&last.includes("(L = 8 → u = 0 ∧ v = 0)"));
 ck("first endpoint width and actual clock",first.includes("8 ≤ W ∧ 10 ≤ k ∧ k-1 < k"));
 ck("same-width NG exact join",first.includes("carry (columnSum p W) W = 0 ∧ nextWidth (columnSum p W) W = W")&&first.includes("nextColumns (columnSum p W) W i = columnSum d W i"));
 ck("clock strengthened through actual predecessor",source.includes("canonical_clock_width_upper (k-1) W p hp")&&source.includes("clock_from_previous_nine k hprevious9"));
 ck("parent invoked on exact current row",source.includes("NineThreeSixTwelveReturnFrontier.actual196_nine_three_six_twelve_return_frontier\n      k W d hcanon hW h0 h1 h2 h3"));
 ck("new endpoint applied to SAME M185 row",source.includes("actual196_thirteen_seven_five_nine_incoming\n    ((k-1)-1) L r u hr (by omega) hu hr0 hr1 hr2 hr3"));
 ck("parent fields returned without weakening",source.includes("hpcols,hplow,hphigh,hL9,hLW,hLpred,hrnext,hrjoin,hu,hrg,hrcols,hrlow,hrhigh,hdeeper"));
 ck("bounded consultation disclosed",helper.consultation.whole_review===false&&helper.consultation.independent_approval===false&&helper.route_correction.published_candidate_defect===false);
 return {schema:"p196-root95-m186-current-source-review-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,raw_public_types:rawMap,raw_expanded_types:auditMap,full_public_types:Object.fromEntries(Object.entries(rawMap).map(([k,v])=>[k,v.trim()])),full_expanded_types:Object.fromEntries(Object.entries(auditMap).map(([k,v])=>[k,v.trim()])),qualification:"Current whole-source and exact-interface review. No inherited proof, author suite, old scalar diagnostic, Lean process, parser or archive invoked."};
}
module.exports={reviewM186};
