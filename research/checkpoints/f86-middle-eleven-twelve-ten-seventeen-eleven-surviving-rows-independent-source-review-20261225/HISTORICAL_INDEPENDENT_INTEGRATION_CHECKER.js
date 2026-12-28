function verifySeventeenElevenIntegration(files,H) {
 const records=[];const ck=(name,pass,actual=null)=>records.push({name,pass:!!pass,actual});
 const J=k=>JSON.parse(files[k]);const eq=(a,b)=>H.canon(a)===H.canon(b);
 const types=J("PUBLIC_TYPES.json"),scope=J("SOURCE_SCOPE.json"),pr=J("reference/PARENT_SOURCE_REVIEW.json");
 const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json"),source=files[recipe.source],parent=files[recipe.parent_source],audit=files["draft/FullTypeAudit.lean.txt"];
 function dec(t,n){const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(t);if(!m)throw Error("Missing declaration "+n);const s=t.slice(m.index);const e=/\n(?:(?:private )?theorem |#print axioms|end )/.exec(s);return s.slice(0,e?e.index:s.length).trimEnd();}
 function typ(t){return t.slice(t.indexOf("\n"),t.indexOf(" := by"));}
 function body(t){return t.slice(t.indexOf(" := by\n")+7);}
 function strip(x){x=x.trim();while(x[0]==="("){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
 function split(x,op){x=strip(x);let d=0;for(let i=0;i<x.length;i++){if("([{".includes(x[i]))d++;if(")]}".includes(x[i]))d--;if(d===0&&x.startsWith(op,i))return[x.slice(0,i).trim(),x.slice(i+op.length).trim()];}throw Error("Top-level "+op+" absent in "+x.slice(0,120));}
 function proj(x,ns){for(const n of ns)x=split(x,"∧")[n-1];return strip(x);}
 function apps(x,n){for(let i=0;i<n;i++)x=split(x,"→")[1];return strip(x);}
 const marker="columnSum d L 9 = 17 →\n",cut=pr.complete_source_type.indexOf(marker)+marker.length;
 const pcon=pr.complete_source_type.slice(cut),pprefix=pr.complete_source_type.slice(0,cut);
 const pub=dec(source,types.endpoint.split(".").pop()),t=typ(pub),pb=body(pub);
 const ppub=dec(parent,scope.parent_endpoint);
 ck("parent source header matches genuine full type",typ(ppub)===pr.complete_source_type);
 ck("current source header matches bound full type",t===types.complete_source_type);
 ck("source entire parent conclusion is literal first conjunct",t.startsWith(pprefix+"    (\n"+pcon+"\n    ) ∧\n"));
 ck("original telescope unchanged",types.public_telescope===pr.public_telescope);
 const tel=types.public_telescope;
 ck("17 named original binders",(tel.match(/\([A-Za-z][A-Za-z0-9_]*\s*:/g)||[]).length===17);
 ck("14 named original premises",(tel.match(/\(h[A-Za-z0-9_]*\s*:/g)||[]).length===14);
 ck("five initial implications",pprefix.endsWith("columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →\n"));
 const mirror=proj(pcon,[1]);
 const middle=proj(apps(proj(mirror,[1,1,1,1,2]),5),[1]);
 ck("public Middle projection selects the actual row predicate",middle.startsWith("TwentiethMiddleRows\n")&&middle.includes("(columnSum d L 20) (Q (columnSum d L) L 19) (Q (columnSum d L) L 20)"));
 const base=apps(proj(mirror,[1,2]),8);
 ck("public U22 projection",proj(base,[2,1])==="columnSum d L 22 = 6");
 ck("public U reflected23 projection",proj(base,[2,2,1])==="carry (columnSum d L) (L - 23) = 1");
 ck("public T22 projection",proj(base,[2,2,2,1])==="T (columnSum d L) L 22 = 13");
 const cur=apps(proj(mirror,[2]),8),two=proj(cur,[2,1]);
 ck("current parent R22 projection",proj(two,[1])==="R (columnSum d L) L 22 = 8");
 ck("current parent T reflected23 projection",proj(two,[2,1])==="carry (T (columnSum d L) L) (L - 23) = 1");
 ck("current parent alternatives retain exact Q22 and R carry correlation",proj(two,[2,2])==="(Q (columnSum d L) L 22 = 17 ∧ carry (R (columnSum d L) L) (L - 23) = 0) ∨\n         (Q (columnSum d L) L 22 = 18 ∧ carry (R (columnSum d L) L) (L - 23) = 1)");
 const existing=apps(proj(pcon,[2]),9);
 ck("five old exclusions are correctly ordered",existing==="columnSum d L 23 ≠ 14 ∧ Q (columnSum d L) L 23 ≠ 3 ∧\n      Q (columnSum d L) L 23 ≠ 4 ∧ Q (columnSum d L) L 23 ≠ 13 ∧\n      Q (columnSum d L) L 23 ≠ 18");
 ck("same canonical predecessor clocks retained",cur.includes("Canonical (orbit 196 (t - 2)) a V")&&cur.includes("Canonical (orbit 196 (t - 1)) p W"));
 ck("same canonical widths supply L26",cur.includes("24 ≤ V ∧ W = V + 1 ∧ L = W + 1"));
 ck("same matched growing relations retained",cur.includes("nextColumns (columnSum a V) V i = columnSum p W i")&&cur.includes("nextColumns (columnSum p W) W i = columnSum d L i"));
 ck("parent predecessor23 lower bound present",cur.endsWith("2 ≤ columnSum p W 23"));
 ck("parent predecessor23 upper and emission present",cur.includes("columnSum p W 23 ≤ 9")&&cur.includes("columnSum d L 23 = (columnSum p W 23 + 1) % 10 + 9"));
 ck("same witness extraction",pb.includes("obtain ⟨_, hTwo, a, p, V, W, hFrame, hMirror, hP23lower⟩ := hCurrent"));
 ck("same witness return",pb.includes("refine ⟨hFuture.1, hFuture.2.1, hFuture.2.2, a, p, V, W, ?_, ?_, hP23lower, hRows⟩"));
 ck("actual row bridge receives same P23",pb.includes("actual_surviving_eleven_rows (columnSum d L) L (columnSum p W 23)"));
 ck("Q22=18 contradictory alternative closed by exact equality",pb.includes('exact False.elim ((by decide : (17 : Nat) ≠ 18) (hQ22seventeen.symm.trans h18))'));
 ck("canonical admissibility derives original U",pb.includes("NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan"));
 ck("three nongrowing admissibility successors",["[T, nextWidth, hcU, if_true]","[R, nextWidth, hcT, if_true]","[Q, nextWidth, hcR, if_true]"].every(x=>pb.includes(x)));
 ck("actual future smallness derived from original history",pb.includes("actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
 const copies=J("EXACT_COPY_BINDINGS.json").copies;
 ck("copy inventory exactly seven parent and three checked components",copies.filter(x=>x.origin==="parent").length===7&&copies.filter(x=>x.origin==="checked_components").length===3);
 for(const x of copies){const current=dec(source,x.name),old=dec(x.origin==="parent"?parent:files["component_evidence/"+x.path],x.name);ck("complete copied declaration "+x.name,current===(x.origin==="parent"?old:"private "+old));}
 const nz=dec(source,"seventeen_future_nonzero"),nb=body(nz),three=dec(source,"seventeen_future_three_exclusions"),tb=body(three);
 ck("nonzero proof exact checked successor prefix",nb.startsWith(tb.slice(0,tb.indexOf("  have reject :"))));
 ck("nonzero contradiction uses same Q23 and reflected24 bound",nb.endsWith("  intro hz\n  have hb := qbit 24\n  rw [hz] at eb23\n  omega"));
 ck("nonzero prefix has required B23 lower bound",nb.includes("have b23lower : 9 ≤ B 23 := by"));
 ck("physical Q23 equation uses correct grown reflected24 index",nb.includes("B 23 = (q 23 + 1) % 10 +\n      (17 + (q 23 + carry q (L - 24)) / 10) % 10"));
 ck("prior concrete ed21 normalization retained",nb.includes("simp only [cl21, Nat.add_zero, ch22] at he"));
 const bridge=dec(source,"actual_surviving_eleven_rows"),bb=body(bridge),oldBridge=body(dec(parent,"actual_seventeen_target_rows"));
 ck("row bridge exact inherited recurrence body",bb.slice(0,bb.indexOf("  exact surviving_eleven_rows"))===oldBridge.slice(0,oldBridge.indexOf("  exact targeted23_rows")));
 ck("row bridge only scalar callee and explicit exclusion arguments changed",bb===oldBridge.replace("exact targeted23_rows","exact surviving_eleven_rows")+"\n    hNotU14 hNot3 hNot4 hNot13 hNot18 hNot5 hNot9 hNot14");
 ck("new source import only exact reviewed parent",eq(source.match(/^import .+$/gm),["import "+scope.parent_module]));
 ck("one public and twelve private declarations",(source.match(/^theorem /gm)||[]).length===1&&(source.match(/^private theorem /gm)||[]).length===12);
 ck("no proof escapes",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|sorryAx)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 const auditStart=audit.indexOf("\nexample")+8,auditEnd=audit.indexOf(" :=\n",auditStart),at=audit.slice(auditStart,auditEnd);
 ck("audit full type agrees with metadata",at===types.complete_literal_audit_type);
 const literalCut=pr.complete_literal_audit_type.indexOf(marker)+marker.length;
 const literalPrefix=pr.complete_literal_audit_type.slice(0,literalCut);
 const literalCon=pr.complete_literal_audit_type.slice(literalCut);
 ck("entire parent expanded literal audit retained",at.startsWith(literalPrefix+"    (\n"+literalCon+"\n    ) ∧\n"));
 const forbiddenAliases=["NineteenSupport","NinePlateau","TwentiethMiddleRows"];
 ck("parent audit expansions not replaced by source aliases",forbiddenAliases.every(x=>!at.includes(x)));
 ck("full original audit application",(audit.match(/^example\b/gm)||[]).length===1&&audit.includes(types.endpoint)&&audit.includes("#print axioms "+types.endpoint));
 const g=J("EXACT_SOURCE_CLOSURE.json");
 ck("frozen graph remains historical62 plus7 plus1",g.accepted_inputs===62&&g.pending_suppliers.length===7&&g.target_modules===1);
 ck("full source remains uncompiled",scope.native_acceptance===false&&scope.execution.full_source_compile===0);
 return {schema:1,status:records.every(x=>x.pass)?"PASS_BOUNDED_SOURCE_INTEGRATION_UNCOMPILED":"BLOCKED_SOURCE_INTEGRATION_FINDING",check_count:records.length,failed:records.filter(x=>!x.pass).length,records,execution:{native:0,source_compile:0,scalar_repeats:0,provider_originals:0},qualification:"Current mathematical integration and exact type/provenance assessment only. No compilation acceptance or global branch closure."};
}
