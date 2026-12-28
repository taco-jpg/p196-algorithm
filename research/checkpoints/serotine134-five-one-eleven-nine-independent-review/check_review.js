function declarations(s){const ms=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],out={};for(let i=0;i<ms.length;i++){const m=ms[i];let t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);const end=t.search(/\n(?:end |#print axioms )/);if(end>=0)t=t.slice(0,end);const doc=t.lastIndexOf("\n/--");if(doc>=0)t=t.slice(0,doc);out[m[3]]={name:m[3],private:!!m[1],body:t.trimEnd()};}return out;}
function rawType(d){const end=d.body.indexOf(":= by");if(end<0)throw Error(d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,end);}
function explicitArgs(t){let i=0,out=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{const t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined).split("\n#print ")[0],p=t.indexOf(":= by");return{raw:t.slice(7,p),call:t.slice(p+5).trim().replace(/^exact\s+/,"")};});}
function checkReview(I,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),E=(name,a,b)=>C(name,JSON.stringify(a)===JSON.stringify(b)),B=I.bodies,J=k=>JSON.parse(B[k]);
 for(const [k,b] of Object.entries(B)){const p=I.references[k];E("whole input "+k,H(b),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
 E("reference count",Object.keys(B).length,I.whole_reference_count);E("reference bytes",Object.values(B).reduce((n,b)=>n+H(b).bytes,0),I.whole_reference_bytes);
 C("ordinary input boundary",Object.values(I.references).every(r=>!(/\/actions\/|\.log(?:$|\?)|\.olean(?:$|\?)|\.zip|\.tar/.test(r.url))));
 const a=J("api"),pr=J("provenance"),d=declarations(B.source),donor=declarations(B.task19),examples=auditExamples(B.audit);
 E("actual source core",J("core-meta").sha,I.source_commit);E("actual source tree",J("core-meta").tree.sha,I.source_tree);
 E("actual bound commit",J("binding-meta").sha,I.binding_commit);C("bound commit retains source parent",J("binding-meta").parents.some(p=>p.sha===I.source_commit));
 E("actual author parent",J("author-meta").parents.map(x=>x.sha),[I.binding_commit]);E("actual final parent",J("final-meta").parents.map(x=>x.sha),[I.author_commit]);E("actual final source",J("final-meta").sha,I.author_final);E("actual final tree",J("final-meta").tree.sha,I.author_final_tree);
 for(const k of ["core","final"]){const root=J(k+"-root"),r=J(k+"-research"),cs=J(k+"-checkpoints"),p=J(k+"-packet");E(k+" root",root.sha,k==="core"?I.source_tree:I.author_final_tree);E(k+" research",root.tree.find(x=>x.path==="research").sha,r.sha);E(k+" checkpoints",r.tree.find(x=>x.path==="checkpoints").sha,cs.sha);E(k+" subject",cs.tree.find(x=>x.path==="actual196-five-one-eleven-nine-incoming").sha,p.sha);E(k+" unchanged source subtree",p.tree.find(x=>x.path==="sources").sha,J("sources-tree").sha);}
 const core=J("core-packet"),fin=J("final-packet"),st=J("sources-tree"),sourceFiles={"source":"FiveOneElevenNineIncoming.lean.txt","audit":"ImportedAudit.lean.txt"};
 for(const [k,path] of Object.entries(sourceFiles)){const pin=H(B[k]),leaf=st.tree.find(x=>x.path===path);E(k+" complete actual leaf",{sha:leaf.sha,size:leaf.size,mode:leaf.mode,type:leaf.type},{sha:pin.git_blob,size:pin.bytes,mode:"100644",type:"blob"});}
 for(const [k,name] of [["core-api","API_BINDINGS.json"],["checkpoint","CHECKPOINT.json"],["mathematics","MATHEMATICS.md"],["scalar-support","NEW_SCALAR_SUPPORT.json"],["provenance","PROVENANCE.json"]]){const pin=H(B[k]),leaf=core.tree.find(x=>x.path===name);E("actual core "+name,{sha:leaf.sha,size:leaf.size},{sha:pin.git_blob,size:pin.bytes});if(k!=="core-api")E("literal final "+name,fin.tree.find(x=>x.path===name),leaf);}
 E("actual bound API leaf",fin.tree.find(x=>x.path==="API_BINDINGS.json").sha,H(B.api).git_blob);
 const binding=J("binding");E("binding source",binding.source_core,I.source_commit);E("binding tree",binding.source_tree,I.source_tree);
 for(const role of ["source","audit"]){E(role+" full pin",a[role+"_pin"],H(B[role]));E(role+" original path",a[role+"_path"],I[role+"_path"]);E(role+" origin",a[role+"_origin_commit"],I.source_commit);E(role+" binding leaf",binding.source_leaves.find(x=>x.path===I[role+"_path"]).leaf.sha,H(B[role]).git_blob);}
 E("bound reviewed_commit",a.reviewed_commit,I.source_commit);E("API binding completed",a.binding_pending,false);E("two numeric imported types",a.explicit_imported_types,2);
 E("nine declarations",Object.keys(d).length,9);E("seven private declarations",Object.values(d).filter(x=>x.private).length,7);E("public endpoint order",Object.values(d).filter(x=>!x.private).map(x=>I.module+"."+x.name),I.endpoints);
 E("accepted supplier only direct import",[...B.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.FiveSmallIncoming"]);E("audit imports current module",[...B.audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[I.module]);
 for(const option of ["set_option autoImplicit false","set_option Elab.async false"]){C("source "+option,B.source.includes(option));C("audit "+option,B.audit.includes(option));}
 C("strict source proof tokens",!/\b(sorry|admit|native_decide|by_contra)\b/.test(B.source));E("source prints",[...B.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),I.endpoints);E("audit prints",[...B.audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),I.endpoints);
 E("exact two examples",examples.length,2);
 for(let i=0;i<I.endpoints.length;i++){const e=I.endpoints[i],t=rawType(d[e.split(".").pop()]),args=explicitArgs(t),ex=examples[i];E(e+" raw source",a.raw_public_types[e],t);E(e+" raw audit",a.raw_expanded_types[e],ex.raw);E(e+" raw equality",ex.raw,t);E(e+" full source",a.full_public_types[e],t.trim());E(e+" full expanded",a.full_expanded_types[e],ex.raw.trim());E(e+" all callers",a.argument_order[e],args);E(e+" caller count",a.explicit_argument_counts[e],args.length);E(e+" exact count",args.length,[8,9][i]);E(e+" exact caller",ex.call,e+" "+args.join(" "));E(e+" raw bytes",H(t).bytes,[492,1045][i]);}
 for(const n of I.helper_names){E("literal accepted helper "+n,d[n].body,donor[n].body);const p=pr.literal_helpers.find(x=>x.name===n);E("helper pin "+n,H(d[n].body),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
 const accepted=J("task19-result").accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions");
 E("accepted Task19 status",accepted.status,"STANDALONE_ACCEPTED_MODULE");E("accepted Task19 source SHA",accepted.source_sha256,H(B.task19).sha256);E("accepted Task19 bytes",accepted.source_bytes,H(B.task19).bytes);C("accepted three PASS receipts",accepted.stage_receipts.length===3&&accepted.stage_receipts.every(x=>x.status==="PASS"));
 const receipt=J("supplier-acceptance"),u=J("union"),p=u.providers.find(x=>x.module==="P196.Direct196Nongrowth.FiveSmallIncoming");
 E("accepted supplier full pin",H(B.supplier),pr.accepted_public_supplier.source_pin);E("supplier passed receipt",receipt.status,"passed");E("supplier source receipt",{bytes:receipt.source.bytes,sha256:receipt.source.sha256,git_blob:receipt.source.blob},H(B.supplier));E("union126",u.providers.length,126);E("selected supplier source",p.source.sha256,H(B.supplier).sha256);E("selected supplier blob",p.source.git_blob,H(B.supplier).git_blob);E("selected supplier object",{bytes:p.object.bytes,sha256:p.object.sha256},receipt.object);E("selected acceptance origin",p.acceptance.record.commit,pr.accepted_public_supplier.acceptance.record.commit);E("accepted supplier endpoint",receipt.endpoints,["Direct196Nongrowth.FiveSmallIncoming.five_small_incoming_cover"]);E("supplier canonical key remains null",p.accepted_key,null);
 const physical=d.admissible_five_one_eleven_nine_profile.body,actual=d.actual196_five_one_eleven_nine_incoming.body,width=d.five_one_eleven_nine_width_eight.body;
 const obligations=[
 ["physical full-cover call",physical,"p L ha (by omega) h0 (Or.inr (Or.inl h1))"],
 ["all growth modes",physical,"rcases hmodes with hng | hg"],
 ["both NG pairs",physical,"rcases hpairs with hgood | hbad"],
 ["NG exact second",physical,"obtain ⟨hp1,hh2⟩ : p 1 = 10 ∧ carry p (L-2) = 1"],
 ["both G pairs",physical,"rcases hcases with hzero | hnine"],
 ["third index",physical,"have hi2 : L-1-2 = L-3 := by omega"],
 ["third low quotient",physical,"carry p 3 = (p 2+1)/10"],
 ["third high quotient",physical,"1 = (p 2+carry p (L-3))/10"],
 ["third emission",physical,"11+10*(carry p 3+1) = 2*p 2+1+carry p (L-3)"],
 ["third exact ports",physical,"third_eleven_scalar (p 2) (carry p 3) (carry p (L-3))"],
 ["fourth bound",physical,"carry_bounded p L ha.2.2.1 4 hL"],
 ["fourth index",physical,"have hi3 : L-1-3 = L-4 := by omega"],
 ["fourth low quotient",physical,"carry p 4 = (p 3+1)/10"],
 ["fourth high quotient",physical,"0 = (p 3+carry p (L-4))/10"],
 ["fourth emission",physical,"9+10*carry p 4 = 2*p 3+1+carry p (L-4)"],
 ["fourth exact ports",physical,"fourth_nine_scalar (p 3) (carry p 4) (carry p (L-4))"],
 ["SAME fourth carry witness",physical,"refine ⟨hng,hwidth,carry p 4,hl4b,?_,?_,?_⟩"],
 ["full low carry proof",physical,"simp only [hc0,hl1,hl2,hl3]"],
 ["full high carry proof",physical,"simp only [hng,hh1,hh2,hh3,hh4]"],
 ["width exhaustive",width,"W = 5 ∨ W = 6 ∨ W = 7"],
 ["width5 reflection",width,"(1 : Nat) = 9"],
 ["width6 reflection",width,"(11 : Nat) = 9"],
 ["width7 parity",width,"(9 : Nat)%2 = 0"],
 ["actual SAME predecessor",actual,"actual_predecessor k W d hk hcanon hW"],
 ["actual SAME profile call",actual,"admissible_five_one_eleven_nine_profile (columnSum p L) L haP hL"],
 ["same width join",actual,"have hLW : L = W := hwidth.symm.trans hnext"],
 ["current admissible row",actual,"NormalizationBridge.canonical_admissible (orbit 196 k) d W hcanon"],
 ["current row width",actual,"(columnSum d W) W haD hW h1 h2 h3"],
 ["SAME k-1 clock bound",actual,"canonical_clock_width_upper (k-1) W p hcanP"],
 ["actual complete tuple",actual,"haBit,hpre,hlow,hhigh⟩"]
 ];
 for(const [n,t,frag]of obligations)C(n,t.includes(frag));
 for(const n of ["third_eleven_scalar","fourth_nine_scalar"]){C(n+" free explicit parameter",d[n].body.includes("(x a b : Nat)"));C(n+" binary case split",d[n].body.includes("rcases hac with rfl | rfl <;> omega"));C(n+" no let-bound subst",!/\blet\b/.test(d[n].body));}
 C("third exact conclusion",d.third_eleven_scalar.body.includes("x = 15 ∧ a = 1 ∧ b = 0"));C("fourth both values retained",d.fourth_nine_scalar.body.includes("x = 4+5*a ∧ b = 0"));
 for(const f of ["carry q (i + 1) = (q i + carry q i) / 10 ∧","carry q (L - i) = (q i + carry q (L - 1 - i)) / 10","nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =","(∀ i, i < L → q i = q (L - 1 - i)) ∧","(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)","K+11 ≤ 4*W ∧ 2*W ≤ K+7"])C("Foundation required interface "+f,B.foundation.includes(f));
 E("recorded third support only",J("scalar-support").third,[[15,1,0]]);E("recorded fourth support only",J("scalar-support").fourth,[[4,0,0],[9,1,0]]);
 E("author57 separate",J("author-report").checks_passed,57);E("author native false",J("author-report").native_acceptance,false);E("author9 ordinary refs",J("author-refs").references.length,9);
 for(const [k,v]of Object.entries(I.operations))E("review operation "+k,v,0);
 return{schema:"p196-five-one-eleven-nine-current-independent-checks-v1",source_commit:I.source_commit,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
