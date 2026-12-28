function check(T,E,V,H){
const checks=[],q=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})}),sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),J=id=>JSON.parse(T[id]),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
const B=J("binding"),A=J("api"),P=J("provenance"),F=J("frames"),RC=J("receipt"),SG=J("supplier_genuine"),BG=J("baseline_genuine"),SA=J("supplier_api"),s=T.source,au=T.audit,m=A.module,endpoint=m+".actual196_ten_thirteen_seven_fourth_ge_seventeen";
function decl(text,name){const mt=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(text);if(!mt)throw Error("missing declaration "+name);const rest=text.slice(mt.index),end=/\n(?:(?:private )?(?:theorem|def) |\/--|#print|end )/.exec(rest);return(end?rest.slice(0,end.index):rest).trim();}
for(const r of E)q("whole immutable reference "+r.id,eq(H(T[r.id]),pin(r)));
q("source actual commit and parent",V.source_meta.sha==="52a09bd1c6bc23566b93159792a5f65e72098457"&&V.source_meta.tree.sha===B.source_tree&&eq(V.source_meta.parents.map(x=>x.sha),["c873277648da7b0753bcdd728825c42036dd3923"]));
q("source exact additive seven-file tree",V.source_delta.length===7&&V.source_delta.every(x=>!x.before&&x.path.startsWith(RC.prefix+"/")&&x.after.type==="blob"&&x.after.mode==="100644")&&V.source_path.leaf.sha==="84454af0f49e797afc4b0d20505d3097599840b5");
for(const[path,p]of Object.entries(B.whole_core_files))q("actual core leaf "+path,V.source_delta.some(x=>x.path===RC.prefix+"/"+path&&x.after.sha===p.git_blob&&x.after.size===p.bytes));
q("binding exact sole source parent",V.binding_meta.sha==="da475057fe8200df897bd46c9bece3e8cfc1167e"&&eq(V.binding_meta.parents.map(x=>x.sha),[V.source_meta.sha]));
q("binding modifies only metadata",V.binding_delta.length===4&&V.binding_delta.every(x=>["ACTUAL_CORE_COMMIT.json","ACTUAL_SOURCE_BINDING.json","API_BINDINGS.json","STATUS.json"].some(n=>x.path===RC.prefix+"/"+n)));
q("author final exact chain and native-pending",V.author_final_meta.sha==="02862b9dd5a455668891144b80cb919b8dbe95b4"&&eq(V.author_final_meta.parents.map(x=>x.sha),[RC.author_commit])&&RC.source_origin===V.source_meta.sha&&RC.binding_commit===V.binding_meta.sha&&RC.native_acceptance===false);
q("author returned150 attributed only",RC.returned_cjs.checks_passed===150&&RC.returned_cjs.checks_failed===0&&RC.returned_mjs.result.checks_passed===150&&RC.returned_mjs.result.checks_failed===0);
q("actual source and audit aliases",["source","audit"].every(role=>A[role+"_origin"]===V.source_meta.sha&&A[role+"_commit"]===V.source_meta.sha&&B[role+"_origin"]===V.source_meta.sha&&A[role+"_path"]===B[role+"_path"]&&eq(pin(A[role]),H(T[role]))&&eq(pin(B[role]),H(T[role]))));
q("separately named module one public theorem",m==="P196.Actual196NongrowthAdjacency.TenThirteenSevenFourthSeventeenLowerBound"&&s.includes("namespace "+m)&&s.includes("end "+m)&&eq([...s.matchAll(/^theorem ([A-Za-z_0-9]+)\b/gm)].map(x=>m+"."+x[1]),[endpoint]));
q("strict safe source options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&au.includes("set_option autoImplicit false")&&!/\b(?:sorry|admit|axiom|unsafe|partial)\b/.test(s)&&!/\bby_contra\b/.test(s));
const imports=s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
q("exact three direct imports",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction"])&&eq(imports,A.direct_imports));
q("baseline exact current genuine retained",BG.schema==="p196-independent-source-api-review-v1"&&BG.status==="SOURCE_API_PASS_NATIVE_PENDING"&&BG.reviewed_commit===P.baseline.origin&&eq(pin(BG.source),H(T.baseline))&&BG.native_acceptance===false&&P.baseline.unchanged===true);
q("current supplier exact source genuine",SG.schema==="p196-independent-source-api-review-v1"&&SG.status==="SOURCE_API_PASS_NATIVE_PENDING"&&SG.reviewed_commit===P.imported_supplier.source_origin&&eq(pin(SG.source),H(T.supplier))&&SG.native_acceptance===false&&SG.checks_failed===0);
q("supplier lower-bound full API literal",SG.endpoints.includes(P.imported_supplier.endpoint)&&SG.full_public_types[P.imported_supplier.endpoint]===SA.full_public_types[P.imported_supplier.endpoint]&&SG.raw_public_types[P.imported_supplier.endpoint]===SA.raw_public_types[P.imported_supplier.endpoint]&&eq(SG.argument_order[P.imported_supplier.endpoint],["k","W","d","hcanon","hW","h0","h1","h2"]));
q("historical supplier review not substituted",P.imported_supplier.historical_genuine.applies_to_new_source===false&&P.imported_supplier.native_acceptance===false&&P.imported_supplier.known_four_wrappers_repaired===true);
q("nineteen declared literal helpers",P.literal_donor.declarations.length===19&&eq(F.retained_private_declarations,P.literal_donor.declarations.map(x=>x.name)));
for(const d of P.literal_donor.declarations)q("literal complete helper "+d.name,decl(s,d.name)===decl(T.baseline,d.name)&&decl(s,d.name)===decl(T.literal_donor,d.name)&&eq(H(decl(s,d.name)),pin(d)));
q("seven exact threshold/proof frames",F.changed_declaration_frames.length===7&&eq(F.new_upper_chain,[16,17,8,3])&&F.existing_terminal_lower===7);
for(const f of F.changed_declaration_frames){
 q("full frame literal input "+f.name,T.baseline.includes(f.before)&&s.includes(f.after)&&eq(H(f.before),f.before_pin)&&eq(H(f.after),f.after_pin));
 let forward=f.before;for(const[i,x]of f.pairs.entries()){q("frame exact occurrence "+f.name+"/"+i,forward.split(x.before).length-1===x.count);forward=forward.split(x.before).join(x.after);}q("frame exact forward "+f.name,forward===f.after);
 let reverse=f.after;for(const x of [...f.pairs].reverse())reverse=reverse.split(x.after).join(x.before);q("frame exact inverse "+f.name,reverse===f.before);
}

const mt=/^theorem actual196_ten_thirteen_seven_fourth_ge_seventeen\b/m.exec(s),raw=s.slice(mt.index+mt[0].length,s.indexOf(":=",mt.index)),ex=[...au.matchAll(/^example\b/gm)];
q("exact one full audit example",ex.length===1&&au.split("\n")[0]==="import "+m);
const eraw=au.slice(ex[0].index+ex[0][0].length,au.indexOf(":=",ex[0].index));
q("full public/imported type exact",raw===eraw&&H(raw).bytes===213&&raw.trim()==="(k W : Nat) (d : Nat → Nat)\n    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)\n    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)\n    (h2 : columnSum d W 2 = 7) :\n    17 ≤ columnSum d W 3");
for(const obj of [A,B]){q("numeric full endpoint count "+obj.schema,obj.explicit_imported_types===1&&eq(obj.endpoints,[endpoint]));for(const[k,v]of Object.entries({raw_public_types:raw,raw_expanded_types:eraw,full_public_types:raw.trim(),full_expanded_types:eraw.trim()}))q("complete endpoint map "+obj.schema+" "+k,eq(obj[k],{[endpoint]:v}));q("exact eight caller order "+obj.schema,eq(obj.argument_order,{[endpoint]:["k","W","d","hcanon","hW","h0","h1","h2"]})&&obj.explicit_argument_counts[endpoint]===8);}
q("literal actual imported caller",au.includes("exact "+endpoint+" k W d hcanon hW h0 h1 h2"));
q("exact source and audit axiom requests",s.match(/^#print axioms .+$/gm)?.join("\n")==="#print axioms "+endpoint&&au.match(/^#print axioms .+$/gm)?.join("\n")==="#print axioms "+endpoint);
const proof=decl(s,"actual196_ten_thirteen_seven_fourth_ge_seventeen");
q("three SAME actual predecessor calls",proof.includes("actual_predecessor k W d hk hcanon hW")&&proof.includes("actual_predecessor (k-1) W p hkP hcanP hW")&&proof.includes("actual_predecessor ((k-1)-1) W q hkQ hcanQ hW"));
q("all fourth bounds use full SAME column joins",proof.includes("rw [hjoinP 3 hfit3]")&&proof.includes("rw [hjoinQ 3 hfit3]")&&proof.includes("rw [hjoinR 3 hfit3]"));
q("all nongrowing width equalities retained",proof.includes("simpa only [nextWidth,if_pos hngP] using hnextP")&&proof.includes("simpa only [nextWidth,if_pos hngQ] using hnextQ")&&proof.includes("simpa only [nextWidth,if_pos hngR] using hnextR")&&["subst L","subst M","subst N"].every(x=>proof.includes(x)));
q("positive clocks derived before each predecessor",proof.includes("actual_positive_clock k W d hcanon hW")&&proof.includes("actual_positive_clock (k-1) W p hcanP hW")&&proof.includes("actual_positive_clock ((k-1)-1) W q hcanQ hW"));
q("terminal lower bound on SAME canonical third predecessor",proof.includes("TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven\n      (((k-1)-1)-1) W r hcanR hW hr0 hr1 hr2")&&proof.includes("Nat.le_trans hbound hr3"));
q("index fit before witness opening",proof.indexOf("have hfit3 : 3 < W")<proof.indexOf("obtain ⟨p,L")&&proof.includes("have hfit0 : 0 < W")&&proof.includes("have hfit1 : 1 < W")&&proof.includes("have hfit2 : 2 < W"));
q("original alternative growth exclusions retained",s.includes("False.elim (growing_ten_thirteen_impossible")&&s.includes("False.elim (growing_five_six_high_third_impossible")&&s.includes("False.elim (growing_two_thirteen_impossible"));
q("literal positive clock source remains conditional actual",decl(s,"actual_positive_clock").includes("canonical_clock_width_upper k W d hc")&&decl(s,"actual_predecessor").includes("Canonical (orbit 196 (k-1)) a L"));
q("all profile carry vectors retained",s.includes("[0,0,0,1]")&&s.includes("[0,0,1,1]")&&s.includes("[0,0,1,0]")&&s.includes("[0,1,0,0]"));
q("public scope contains no extra witness assumptions",!raw.includes("Admissible")&&!raw.includes("NgCell")&&!raw.includes("False")&&raw.includes("Canonical (orbit 196 k) d W")&&raw.includes("5 ≤ W"));
q("baseline corollary only omitted in new module",T.baseline.includes("theorem "+F.omitted_baseline_corollary)&&!s.includes("theorem "+F.omitted_baseline_corollary)&&F.baseline_unchanged===true);
const diagnostics=[];
for(const cfg of [{name:"first_small_fourth",lo:1,hi:1,maxY:16,maxX:17},{name:"second_small_fourth",lo:0,hi:0,maxY:17,maxX:8},{name:"third_small_fourth",lo:1,hi:0,maxY:8,maxX:3}]){
 let tried=0,satisfied=0;const failures=[],max=[];
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){tried++;const y=2*x+cfg.lo+b-10*(a+cfg.hi);if(y<0||a!==Math.floor((x+cfg.lo)/10)||cfg.hi!==Math.floor((x+b)/10)||y>cfg.maxY)continue;satisfied++;max.push(x);if(x>cfg.maxX)failures.push({x,y,a,b});}
 diagnostics.push({...cfg,tried,satisfied,maximumObserved:Math.max(...max),failures});q("new bounded scalar implication "+cfg.name,tried===76&&satisfied>0&&failures.length===0&&Math.max(...max)===cfg.maxX);
}
q("third-cell x9 wrap preserved at the boundary",Math.floor((9+1)/10)===1&&Math.floor((9+0)/10)===0&&2*9+1+0-10*(1+0)===9&&decl(s,"third_small_fourth").includes("rcases ha01 with ha0 | ha1"));
q("current source native status honest",P.status==="SOURCE_ONLY_UNCOMPILED"&&A.native_acceptance===false&&B.native_acceptance===false&&F.native_acceptance===false);
q("current standard genuine contract retained",T.strict_contract.includes('STANDARD = "p196-independent-source-api-review-v1"')&&T.strict_contract.includes('"standard-endpoint-maps-trimmed"')&&T.strict_contract.includes('"exact-count"'));
return{checks,diagnostics};
}
module.exports={check};