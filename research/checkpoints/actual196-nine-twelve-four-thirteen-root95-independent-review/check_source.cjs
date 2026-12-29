function verify(Z,H){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const R=Z.refs,A=JSON.parse(Z.api),B=JSON.parse(Z.binding),I=JSON.parse(R["current/TYPE_INVENTORY.json"].text),P=JSON.parse(R["current/HELPER_PROVENANCE.json"].text),D=JSON.parse(R["current/DEPENDENCY_BINDINGS.json"].text),S=JSON.parse(R["current/SOURCE_STATUS.json"].text);
 const pin=(text,p)=>{const h=H(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 ck("current core metadata",Z.core_meta.sha==="b1645b295d40a5c877e34001e32c4da6d8ecfdb8"&&Z.core_meta.tree.sha===B.source_tree&&B.source_commit===Z.core_meta.sha);
 ck("current binding parent",Z.binding_meta.sha==="b67623653d09fc89d6891c07daa3dd6c80667b94"&&Z.binding_meta.parents.length===1&&Z.binding_meta.parents[0].sha===Z.core_meta.sha);
 ck("whole untruncated core subtree",Z.core_tree.truncated===false&&Z.core_tree.sha===B.source_subtree&&Z.core_tree.sha===Z.core_path.leaf.sha);
 const leaves=Object.fromEntries(Z.core_tree.tree.map(x=>[x.path,x]));
 for(const r of Object.values(R)){ck("whole reference "+r.id,pin(r.text,r.pin));if(r.id.startsWith("current/")){const l=leaves[r.id.slice(8)];ck("actual current leaf "+r.id,l&&l.sha===r.pin.git_blob&&l.size===r.pin.bytes&&l.mode==="100644");}}
 ck("complete independently fetched source",Z.source===R["current/sources/NineTwelveFourThirteenIncomingCover.lean.txt"].text&&pin(Z.source,A.source));
 ck("complete independently fetched audit",Z.audit===R["current/sources/ImportedAudit.lean.txt"].text&&pin(Z.audit,A.audit));
 ck("complete independently fetched API",Z.api===R["binding/API_BINDINGS.json"].text);
 ck("complete independently fetched binding",Z.binding===R["binding/ACTUAL_SOURCE_BINDING.json"].text);
 ck("source-only current status",S.status==="SOURCE_ONLY_UNCOMPILED"&&S.native_acceptance===false&&B.native_acceptance===false);
 ck("exact module namespace",Z.source.includes("namespace "+A.module+"\n")&&A.module==="P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenIncomingCover");
 const decl=[...Z.source.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)/gm)];
 ck("24 declarations22private2public",decl.length===24&&decl.filter(m=>m[1]).length===22&&decl.filter(m=>!m[1]).length===2);
 const src=Z.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const aud=Z.audit.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 for(const token of ["sorry","admit","native_decide","unsafe","implemented_by","extern"]){ck("source excludes "+token,!new RegExp("\\b"+token+"\\b").test(src));ck("audit excludes "+token,!new RegExp("\\b"+token+"\\b").test(aud));}
 ck("no new assumed theorem",!/^\s*(axiom|constant|opaque)\b/m.test(src)&&!/^\s*(axiom|constant|opaque)\b/m.test(aud));
 ck("no evaluation or metaprogram",!/#eval|run_tac|elab\s|macro\s/.test(src));
 ck("fixed source Lean options",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false")&&src.includes("set_option maxHeartbeats 4000000")&&src.includes("set_option maxRecDepth 100000"));
 const imports=[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]);ck("two accepted imports only",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary"])&&eq(D.direct_imports,imports)&&D.unaccepted_imports.length===0);
 const U=JSON.parse(R["accepted/union139"].text);for(const n of imports){const p=U.providers.find(x=>x.module===n);ck("accepted supplier "+n,!!p&&p.source&&p.object);const r=n.endsWith("GrowingNineUpperCutBoundary")?R["accepted/boundary"]:R["accepted/foundation"];ck("supplier exact source "+n,p&&p.source.sha256===r.pin.sha256&&p.source.bytes===r.pin.bytes&&p.source.git_blob===r.pin.git_blob);}
 const pub=[...Z.source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:A.module+"."+m[1],raw:Z.source.slice(m.index+m[0].length,Z.source.indexOf(":=",m.index+m[0].length))}));
 const ex=[...Z.audit.matchAll(/^example\b/gm)].map(m=>Z.audit.slice(m.index+m[0].length,Z.audit.indexOf(":=",m.index+m[0].length)));
 ck("exact two endpoint order",eq(pub.map(x=>x.name),A.endpoints)&&pub.length===2&&ex.length===2);
 ck("raw byte lengths2477/284",eq(pub.map(x=>H(x.raw).bytes),[2477,284]));
 for(let i=0;i<pub.length;i++){const {name,raw}=pub[i];for(const [packet,label] of [[A,"actual API"],[I,"core inventory"]]){ck(label+" full raw public "+name,packet.raw_public_types[name]===raw);ck(label+" full raw audit "+name,packet.raw_expanded_types[name]===ex[i]);ck(label+" full public "+name,packet.full_public_types[name]===raw.trim());ck(label+" full audit "+name,packet.full_expanded_types[name]===ex[i].trim());ck(label+" exact10caller "+name,packet.explicit_argument_counts[name]===10&&eq(packet.argument_order[name],["k","W","d","u","hcanon","hW","hu","h0","h1","h2"]));}
 ck("full current type equality "+name,raw.trim()===ex[i].trim());
 ck("explicit complete call "+name,Z.audit.includes("exact "+name+" k W d u hcanon hW hu h0 h1 h2"));
 ck("complete source and audit axiom commands "+name,Z.source.split("#print axioms "+name).length===2&&Z.audit.split("#print axioms "+name).length===2);
 }
 ck("11 literal utility declarations",P.literal_complete_declarations.length===11&&P.count===11);
 for(const p of P.literal_complete_declarations){const raw=R["donor/source"].text.slice(p.start,p.end);ck("donor declaration pin "+p.name,pin(raw,p));ck("current literal utility "+p.name,Z.source.includes(raw));}
 const cover=pub[0].raw,compact=pub[1].raw;
 for(const [label,s] of Object.entries({canonical:"Canonical (orbit 196 (k-1)) p L",admissible:"Admissible L (columnSum p L)",strict_clock:"k-1 < k",full_join:"∀ i : Nat, i < W →",next_width:"nextWidth (columnSum p L) L = W",ng:"[4,16,1+5*u]",g0:"[18,3+9*a,1+9*b]",g1:"[18,3,9]",ng_carries:"[0,1,0,1-u]",g0_carries:"[1,a,b,c]",g1_carries:"[1,0,1,1]",current_cut:"carry (columnSum d W) (W-3) = 0",actual_width:"6 ≤ W ∧ 5 ≤ k",g1_width:"7 ≤ L ∧ 8 ≤ W ∧ 9 ≤ k",small5:"L = 5 → b = 1 ∧ c = a",small6:"L = 6 → c = b",small7:"L = 7 → columnSum d W 3 % 2 = 0",small8:"L = 8 → columnSum d W 3 ≤ 8"}))ck("public retains "+label,cover.includes(s));
 ck("compact width statement",compact.includes("6 ≤ W ∧ 5 ≤ k ∧ (W = 6 → u = 1 ∨ columnSum d W 3 = 4)"));
 ck("explicit existing boundary call",src.includes("GrowingNineUpperCutBoundary.growing_nine_zero_low_upper_one_forces_next_upper_zero")&&src.includes("p L ha hg 2 (by omega) hp2 hl3 hh3"));
 ck("current-row carry transported by full join",src.includes("have hcutJoin := carry_congr_upto")&&src.includes("(nextColumns (columnSum p L) L) (columnSum d W) W hpjoin")&&src.includes("hcutJoin.symm.trans hcutSource"));
 ck("all incoming branches retained",src.includes("by_cases hpng : carry (columnSum p L) L = 0")&&src.includes("rcases hu01 with hu0 | hu1"));
 ck("NG middle boundaries explicit",src.includes("have hnot4 : L ≠ 4")&&src.includes("have hnot5 : L ≠ 5")&&src.includes("have hcase6 : L = 6 → u = 1"));
 ck("growing-high middle boundaries explicit",src.includes("have hnot6 : L ≠ 6")&&src.includes("have hcase7 : L = 7")&&src.includes("have hcase8 : L = 8"));
 ck("diagnostic remains unexecuted by review",S.diagnostic.executions===1&&S.diagnostic.assignments===760&&S.diagnostic.eligible===111&&S.diagnostic.failures===0&&S.diagnostic.qualification==="New bounded scalar diagnostic only; no orbit/old-suite/native credit.");
 ck("no scope broadening or native claim",S.fixed_native_six_scope_changed===false&&S.operations.native_invocations===0&&S.operations.original_requests===0&&S.operations.accepted_proof_replays===0);
 return{schema:"root95-m190-independent-source-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Whole source/API and proof-structure review. No Lean invocation, new scalar execution, donor proof replay, original or parser operation."};
}
module.exports={verify};