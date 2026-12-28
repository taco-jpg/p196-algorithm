function declarations(s){const ms=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],out={};for(let i=0;i<ms.length;i++){const m=ms[i];let t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);const end=t.search(/\n(?:end |#print axioms )/);if(end>=0)t=t.slice(0,end);const doc=t.lastIndexOf("\n/--");if(doc>=0)t=t.slice(0,doc);out[m[3]]={name:m[3],private:!!m[1],body:t.trimEnd()};}return out;}
function rawType(d){const end=d.body.indexOf(":= by");if(end<0)throw Error(d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,end);}
function explicitArgs(t){let i=0,out=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{const t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined).split("\n#print ")[0],p=t.indexOf(":= by");return{raw:t.slice(7,p),call:t.slice(p+5).trim().replace(/^exact\s+/,"")};});}

function checkReview(I,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),E=(name,a,b)=>C(name,JSON.stringify(a)===JSON.stringify(b)),B=I.bodies,J=k=>JSON.parse(B[k]),head=d=>d.body.slice(0,d.body.indexOf(":=")),occ=(s,t)=>s.split(t).length-1;
 for(const [k,b] of Object.entries(B)){const p=I.references[k];E("complete ordinary reference "+k,H(b),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
 E("whole reference count",Object.keys(B).length,I.whole_reference_count);E("whole reference bytes",Object.values(B).reduce((n,b)=>n+H(b).bytes,0),I.whole_reference_bytes);
 C("ordinary input boundary",Object.values(I.references).every(r=>!(/\/actions\/|\.log(?:$|\?)|\.olean(?:$|\?)|\.zip(?:$|\?)|\.tar(?:$|\?)/.test(r.url))));
 const api=J("api"),binding=J("binding"),d=declarations(B.source),before=declarations(B["before-source"]),base=declarations(B["baseline-source"]),examples=auditExamples(B.audit),ext=J("extension"),repair=J("repair"),author=J("author-inputs");
 E("current actual core",J("core-meta").sha,I.source_commit);E("current actual core tree",J("core-meta").tree.sha,I.source_tree);E("current core sole parent",J("core-meta").parents.map(p=>p.sha),[I.before_author_final]);
 E("original audit core",J("audit-origin-meta").sha,I.audit_origin);E("original before-source authority",I.before_source,I.audit_origin);
 E("historical author sole source parent",J("before-author-meta").parents.map(p=>p.sha),[I.before_source]);
 E("current author final",J("final-meta").sha,I.author_final);E("current final sole core parent",J("final-meta").parents.map(p=>p.sha),[I.source_commit]);E("current final tree",J("final-meta").tree.sha,I.author_final_tree);
 for(const prefix of ["core","final","audit-origin"]){const root=J(prefix+"-root"),r=J(prefix+"-research"),cs=J(prefix+"-checkpoints"),p=J(prefix+"-packet");
   E(prefix+" root binding",root.sha,prefix==="core"?I.source_tree:prefix==="final"?I.author_final_tree:J("audit-origin-meta").tree.sha);
   E(prefix+" research binding",root.tree.find(x=>x.path==="research").sha,r.sha);
   E(prefix+" checkpoints binding",r.tree.find(x=>x.path==="checkpoints").sha,cs.sha);
   E(prefix+" packet binding",cs.tree.find(x=>x.path==="actual196-two-ten-fifteen-four-return-frontier").sha,p.sha);
   E(prefix+" sources tree",p.tree.find(x=>x.path==="sources").sha,J(prefix==="audit-origin"?"audit-origin-sources":"sources-tree").sha);
 }
 for(const [k,name] of [["source","TwoTenFifteenFourReturnFrontier.lean.txt"],["audit","ImportedAudit.lean.txt"]]){const h=H(B[k]),leaf=J("sources-tree").tree.find(x=>x.path===name);E("actual current leaf "+k,{sha:leaf.sha,size:leaf.size,mode:leaf.mode,type:leaf.type},{sha:h.git_blob,size:h.bytes,mode:"100644",type:"blob"});}
 const auditLeaf=J("audit-origin-sources").tree.find(x=>x.path==="ImportedAudit.lean.txt");E("original full audit leaf",{sha:auditLeaf.sha,size:auditLeaf.size},{sha:H(B.audit).git_blob,size:H(B.audit).bytes});
 E("final bound source tree literal",J("final-packet").tree.find(x=>x.path==="sources").sha,J("core-packet").tree.find(x=>x.path==="sources").sha);
 for(const [key,name] of [["api","API_BINDINGS.json"],["binding","ACTUAL_SOURCE_BINDING.json"],["author-inputs","AUTHOR_INPUTS.json"],["extension","SOURCE_EXTENSION.json"],["repair","COMPATIBILITY_REPAIR.json"],["author-status","SOURCE_STATUS.json"],["author-checks","CHECKS.json"],["author-receipt","PUBLICATION_READBACK.json"]]){const leaf=J("final-packet").tree.find(x=>x.path===name),h=H(B[key]);E("whole final leaf "+name,{sha:leaf.sha,size:leaf.size},{sha:h.git_blob,size:h.bytes});}
 E("API current source string",api.source_origin,I.source_commit);E("API original audit string",api.audit_origin,I.audit_origin);
 E("binding actual source commit",binding.actual_source_commit,J("core-meta"));E("binding source string",binding.source_origin,I.source_commit);E("binding audit string",binding.audit_origin,I.audit_origin);E("binding pending false",binding.source_core_identity_pending,false);
 for(const role of ["source","audit"]){E(role+" exact API path",api[role].path,I[role+"_path"]);const p=api[role];E(role+" exact API pin",{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob},H(B[role]));E(role+" binding literal",binding[role],api[role]);}
 E("module",api.module,I.module);E("three complete endpoints",api.endpoints,I.endpoints);E("numeric imported count",api.explicit_imported_types,3);E("audit examples count",examples.length,3);E("public declarations count",Object.values(d).filter(x=>!x.private).length,3);E("complete declarations count",Object.keys(d).length,23);
 const imports=[...B.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);E("exact three imports",imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Direct196Nongrowth.TwoTenTwelveIncoming"]);E("API imports",api.imports,imports);
 E("audit module import",[...B.audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[I.module]);
 E("all source axiom prints",[...B.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),I.endpoints);E("all audit axiom prints",[...B.audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),I.endpoints);
 C("strict source options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(t=>B.source.includes(t)));
 C("no placeholder or unavailable by_contra",!(/\b(?:sorry|admit|native_decide|by_contra)\b/.test(B.source)));
 const rawLens=[947,1165,1902];
 for(let i=0;i<I.endpoints.length;i++){const e=I.endpoints[i],n=e.split(".").pop(),raw=rawType(d[n]),a=explicitArgs(raw),ex=examples[i];E("raw length "+n,H(raw).bytes,rawLens[i]);E("full source type "+n,api.full_public_types[e],raw.trim());E("raw source type "+n,api.raw_public_types[e],raw);E("full imported type "+n,api.full_expanded_types[e],ex.raw.trim());E("raw imported type "+n,api.raw_expanded_types[e],ex.raw);E("whole imported-source equality "+n,ex.raw,raw);E("nine explicit callers "+n,a.length,9);E("argument order "+n,api.argument_order[e],a);E("numeric argument count "+n,api.explicit_argument_counts[e],9);E("complete caller "+n,ex.call,e+" "+a.join(" "));E("API caller "+n,api.calls[e],{name:e,args:a});E("public declaration unchanged by repair "+n,d[n].body,before[n].body);}
 for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){E("binding complete "+map,binding[map],api[map]);E("exact endpoint keys "+map,Object.keys(api[map]),I.endpoints);}
 E("repair before origin",repair.before_source.commit,I.before_source);E("repair audit origin",repair.audit_origin,I.audit_origin);
 E("repair before whole pin",{bytes:repair.before_source.bytes,sha256:repair.before_source.sha256,git_blob:repair.before_source.git_blob},H(B["before-source"]));
 E("repair after whole pin",{bytes:repair.after_source.bytes,sha256:repair.after_source.sha256,git_blob:repair.after_source.git_blob},H(B.source));
 E("repair occurrence before",occ(B["before-source"],repair.frame.before),1);E("repair occurrence after",occ(B.source,repair.frame.after),1);
 E("complete repair forward",B["before-source"].replace(repair.frame.before,repair.frame.after),B.source);E("complete repair inverse",B.source.replace(repair.frame.after,repair.frame.before),B["before-source"]);E("exact repair byte delta",H(B.source).bytes-H(B["before-source"]).bytes,54);
 E("only intended declaration changed",Object.keys(before).filter(n=>before[n].body!==d[n].body),["two_ten_fifteen_four_nongrowing_profile"]);
 for(const n of Object.keys(before)){E("literal current header "+n,head(d[n]),head(before[n]));if(n!=="two_ten_fifteen_four_nongrowing_profile")E("literal unaffected body "+n,d[n].body,before[n].body);}
 E("named-equality repair only",repair.frame.after,"      have hbCases : b = 0 ∨ b = 1 := by omega\n      rcases hbCases with hb0 | hb1\n      · rw [hb0]\n        omega\n      · rw [hb1]\n        omega\n");
 C("no let-bound rfl split in repaired profile",!d.two_ten_fifteen_four_nongrowing_profile.body.includes("rcases hbCases with rfl"));
 E("baseline complete source",ext.baseline_source.content,B["baseline-source"]);E("baseline complete audit",ext.baseline_audit.content,B["baseline-audit"]);
 E("baseline19 declarations",Object.keys(base).length,19);
 for(const n of Object.keys(base))E("baseline mathematical body reused before correction "+n,base[n].body,before[n].body);
 E("four added complete declarations",Object.keys(d).filter(n=>!base[n]),ext.added_declarations);
 E("current inherited18 literal declarations",Object.keys(base).filter(n=>base[n].body===d[n].body).length,18);
 let f=B["baseline-source"];for(let i=0;i<ext.source_frames.length;i++){const v=ext.source_frames[i];E("forward frame unique "+i,occ(f,v.before),1);f=f.replace(v.before,v.after);}E("whole baseline-current forward",f,B.source);
 let r=B.source;for(let i=ext.source_frames.length-1;i>=0;i--){const v=ext.source_frames[i];E("inverse frame unique "+i,occ(r,v.after),1);r=r.replace(v.after,v.before);}E("whole baseline-current inverse",r,B["baseline-source"]);
 E("whole original audit forward",ext.audit_frame.before,B["baseline-audit"]);E("whole expanded audit after",ext.audit_frame.after,B.audit);E("repair ledger embedded literal",ext.compatibility_repair,repair);
 const br=J("baseline-genuine");E("baseline actual report commit",J("baseline-genuine-meta").sha,I.baseline_review_commit);E("baseline report source",br.reviewed_commit,I.baseline_source_commit);E("baseline report pending status",br.status,"SOURCE_API_PASS_NATIVE_PENDING");E("baseline source bytes",br.source.bytes,H(B["baseline-source"]).bytes);E("baseline source Git",br.source.git_blob,H(B["baseline-source"]).git_blob);E("baseline audit Git",br.audit.git_blob,H(B["baseline-audit"]).git_blob);E("historical58 separately attributed",br.checks_passed,58);E("baseline failures",br.checks_failed,0);E("baseline endpoint count",br.endpoints.length,1);E("baseline first raw type",br.raw_public_types[I.endpoints[0]],api.raw_public_types[I.endpoints[0]]);E("baseline does not cover new frontier",br.larger_frontier_unfinished,true);
 E("complete current author source held",author.source,B.source);E("complete current author audit held",author.audit,B.audit);E("current author API literal",author.api,api);E("current author extension literal",author.extension,ext);
 for(const ref of author.ordinary_references)E("author complete reference "+ref.path,H(ref.content),ref.hash);
 const donor=declarations(B["helper-donor"]);E("thirteen literal utility donors",I.helper_names.length,13);for(const n of I.helper_names)E("whole literal accepted donor "+n,d[n].body,donor[n].body);
 const acc=J("supplier-acceptance");E("supplier exact module",acc.module,"P196.Direct196Nongrowth.TwoTenTwelveIncoming");E("supplier accepted status",acc.status,"passed");E("supplier full source pin",{bytes:acc.source.bytes,sha256:acc.source.sha256,git_blob:acc.source.blob},H(B.supplier));E("supplier full audit pin",{bytes:acc.imported_audit_source.bytes,sha256:acc.imported_audit_source.sha256,git_blob:acc.imported_audit_source.blob},H(B["supplier-audit"]));C("supplier exact consumed endpoint",acc.endpoints.includes("Direct196Nongrowth.TwoTenTwelveIncoming.two_ten_twelve_incoming_cover"));E("supplier same object preserved",acc.same_object_preserved,true);
 const S=(name,decl,parts)=>C(name,parts.every(p=>d[decl].body.includes(p)));
 S("accepted cover keeps both actual growth alternatives","two_ten_fifteen_four_nongrowing_profile",["two_ten_twelve_incoming_cover p L ha (by omega) h0 (Or.inl h1)","rcases hcover.2.2.2.2 with hngPorts | hgPorts","rcases hgPorts with","rcases hsecond with"]);
 S("nongrowing first row retains all fourth-four carries","two_ten_fifteen_four_nongrowing_profile",["ng_cell p L 2 0 0 15","ng_cell p L 3 0 1 4","p 3 = 12","carry p 4 = 1","carry p (L-4) = 0"]);
 S("growing alternative uses SAME reflected bits","two_ten_fifteen_four_nongrowing_profile",["let a := carry p (L-1)","let b := carry p (L-2)","let c := carry p (L-3)","change b = (p 2+c)/10 at hback2","two_ten_fifteen_growing_third_scalar (p 2) a b c"]);
 S("repaired reflected lower-bound applies to same fourth emission","two_ten_fifteen_four_nongrowing_profile",["rw [h3,hp2] at he3","have hreflect : 6 ≤ (7+9*b+c)%10","rw [hb0]","rw [hb1]"]);
 const gp="one_five_seven_twelve_growing_profile";
 S("outer1 rejects nongrowth on same admissible row",gp,["carry_bounded p L ha.2.2.1 L","by_cases hng : carry p L = 0","DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng","(growing_head p L 1 ha hg h0)"]);
 for(const [bit,n] of [["a",1],["b",2],["c",3],["t",4]])S("actual reflected "+bit+" and binary bound",gp,["let "+bit+" := carry p (L-"+n+")","carry_bounded p L ha.2.2.1 (L-"+n+")"]);
 S("same second-column quotient/emission interface",gp,["change a = (p 1+b)/10 at hback1","rw [h1,hp0,hl1] at he1","one_five_second_scalar (p 1) a b","change (p 1+carry p 1)/10 = a","rw [hp1,hl1]"]);
 S("same third-column quotient/emission interface",gp,["change b = (p 2+c)/10 at hback2","rw [h2,hp1,hl2] at he2","one_five_seven_growing_third_scalar (p 2) a b c","change (p 2+carry p 2)/10 = b","rw [hp2,hl2]"]);
 S("same fourth-column quotient/emission interface",gp,["change c = (p 3+t)/10 at hback3","rw [h3,hp2,hl3] at he3","one_five_seven_twelve_growing_fourth_scalar (p 3) b c t","change (p 3+carry p 3)/10 = c","rw [hp3,hl3]"]);
 S("all low/high vectors and fourth9 retained",gp,["[10,4+9*a,3+9*b,9+9*c]","[0,1,a,b,c]","[1,a,b,c,t]","b ≤ c ∧ t ≤ c"]);
 S("width4 reflection",gp,["have hnot4 : L ≠ 4","ha.2.2.2.1 0","have hs03 : p 0 = p 3","[h4,Nat.reduceSub]"]);
 S("width5 reflection",gp,["have hnot5 : L ≠ 5","ha.2.2.2.1 1","have hs13 : p 1 = p 3","[h5,Nat.reduceSub]"]);
 S("width6 reflection",gp,["have hnot6 : L ≠ 6","ha.2.2.2.1 2","have hs23 : p 2 = p 3","[h6,Nat.reduceSub]"]);
 S("L7 parity and exact carry overlap",gp,["have h7 : L = 7 → c = 1 ∧ t = b","ha.2.2.2.2 3","rw [hp3] at hcentral","have hc3 : carry p 3 = t","hc3.symm.trans hl3"]);
 S("L8 exact carry overlap",gp,["have h8 : L = 8 → c = t","have hc4 : carry p 4 = t","exact hl4.symm.trans hc4"]);
 S("exact growing width and complete returned tuple",gp,["have hwidth : nextWidth p L = L+1","simp only [nextWidth,if_neg hng]","⟨a,b,c,t,hab,hbb,hcb,htb,hg,hwidth,hL7,?_,?_,?_,hbc,htc,h7,h8⟩"]);
 const actual="actual196_one_five_seven_twelve_incoming";
 S("actual same predecessor and joined four columns",actual,["actual_predecessor k W d hk hcanon hW","one_five_seven_twelve_growing_profile (columnSum p L) L ha hL","((hjoin 0 (by omega)).trans h0)","((hjoin 3 (by omega)).trans h3)"]);
 S("exact Lplus1 width and transported W8",actual,["have hplus : L+1 = W := hwidth.symm.trans hnext","Nat.add_le_add_right hL7 1","exact hplus ▸ hb"]);
 S("all actual witnesses and guards returned",actual,["⟨hW8,hk,hstrict,p,L,a,b,c,t,hp,ha,hL7,hplus,hnext,hjoin,","hab,hbb,hcb,htb,hg,hpre,hlow,hhigh,hbc,htc,h7,h8⟩"]);
 const composite="actual196_two_ten_fifteen_four_return_frontier";
 S("first actual witness on same k W d",composite,["actual196_two_ten_fifteen_four_incoming k W d hcanon hW h0 h1 h2 h3","p,hcanP,haP,hstrictP,hngP,hnextP,hjoinP"]);
 S("second actual witness uses exact first p clock",composite,["actual196_one_five_seven_twelve_incoming (k-1) W p hcanP hW hp0 hp1 hp2 hp3","q,L,a,b,c,t,hcanQ,haQ,hL7,hplus,hnextQ,hjoinQ"]);
 S("clock bound evaluated at exact retained first predecessor",composite,["canonical_clock_width_upper (k-1) W p hcanP","same_predecessor_clock_minimum k W hW8 hbound"]);
 S("clock arithmetic has isolated Nat-only context","same_predecessor_clock_minimum",["(k W : Nat) (hW : 8 ≤ W) (hbound : 2*W ≤ (k-1)+7)","10 ≤ k := by\n  omega"]);
 S("full two-row tuple and both joins returned",composite,["⟨hk10,hW8,p,q,L,a,b,c,t,hcanP,haP,hstrictP,hngP,hnextP,hjoinP,","?_,?_,?_,hcanQ,haQ,hstrictQ,hL7,hplus,hnextQ,hjoinQ,","hab,hbb,hcb,htb,hgQ,hpreQ,hlowQ,hhighQ,hbc,htc,h7,h8⟩"]);
 const finalRaw=rawType(d[composite]);
 C("both canonical clocks retained",["Canonical (orbit 196 (k-1)) p W","Canonical (orbit 196 ((k-1)-1)) q L"].every(t=>finalRaw.includes(t)));
 C("two full pointwise joins retained",occ(finalRaw,"(∀ i : Nat, i < W →")===2);
 C("both strict descents retained",["k-1 < k","(k-1)-1 < k-1"].every(t=>finalRaw.includes(t)));
 C("first row and complete first carry vectors retained",["[1,5,7,12]","[0,0,0,0,1]","[0,0,0,1,0]"].every(t=>finalRaw.includes(t)));
 C("second row and complete second carry vectors retained",["[10,4+9*a,3+9*b,9+9*c]","[0,1,a,b,c]","[1,a,b,c,t]"].every(t=>finalRaw.includes(t)));
 C("both width boundary guards retained",["(L = 7 → c = 1 ∧ t = b)","(L = 8 → c = t)"].every(t=>finalRaw.includes(t)));
 E("author92 attributed",J("author-checks").passed,92);E("author failures0",J("author-checks").failed,0);E("author returned92 attributed",J("author-receipt").returned_checks,92);E("receipt current source",J("author-receipt").source_core,I.source_commit);E("receipt original audit",J("author-receipt").audit_origin,I.audit_origin);
 E("preserved nonpass progress",J("progress-report").status,"REVIEW_IN_PROGRESS_SOURCE_CORRECTION_PENDING");E("progress source authority",J("progress-objection").source_commit,I.before_source);
 E("source review only",api.native_acceptance,false);C("no excluded action",Object.values(I.operations).every(x=>x===0));
 return{schema:"p196-two-ten-fifteen-four-independent-checks-v1",source_commit:I.source_commit,audit_origin:I.audit_origin,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
