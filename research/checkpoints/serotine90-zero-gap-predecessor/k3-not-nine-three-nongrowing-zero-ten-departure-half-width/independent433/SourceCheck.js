function reviewZeroTenHalfWidth433(I,U){
 const A=JSON.parse(I.author_input.body),P=A.pool,body=r=>P[A.roles[r]].body;
 const out=[],id=b=>U.rawIdentity(U.utf8Encode(b,33554432)),eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const check=(name,f)=>{try{const v=f();out.push({name,pass:v===true,evidence:v===true?undefined:v});}catch(e){out.push({name,pass:false,error:String(e)});}};
 function splitHT(x){let d=0;for(let n=0;n<x.length;n++){if("([{".includes(x[n]))d++;else if(")]}".includes(x[n]))d--;else if(x[n]===":"&&d===0)return{header:x.slice(0,n).trim(),type:x.slice(n+1).trim()};}throw Error("header/type colon");}
 function theorem(s,name){const mark="theorem "+name,a=s.indexOf(mark),b=s.indexOf(" := by",a);if(a<0||b<0)throw Error("theorem "+name);const x=splitHT(s.slice(a+mark.length,b));return {...x,proof:s.slice(b+6,s.indexOf("\n#print",b)).trim()};}
 function topAnd(x){let d=0;for(let n=0;n<x.length;n++){if("([{".includes(x[n]))d++;else if(")]}".includes(x[n]))d--;else if(x[n]==="∧"&&d===0)return[x.slice(0,n).trim(),x.slice(n+1).trim()];}throw Error("top conjunction");}
 function deparen(x){x=x.trim();if(x[0]!=="("||x[x.length-1]!==")")throw Error("parent parentheses");return x.slice(1,-1).trim();}
 function args(h){let d=0,a=-1,n=0;for(let k=0;k<h.length;k++){if(h[k]==="("){if(d===0)a=k+1;d++;}else if(h[k]===")"){d--;if(d===0){const t=h.slice(a,k);n+=t.slice(0,t.indexOf(":")).trim().split(/\s+/).length;}}}return n;}
 function priv(s,n){const a=s.indexOf("private theorem "+n),z=s.indexOf("\n\n",a);if(a<0)throw Error("private "+n);return s.slice(a,z<0?s.length:z).trim();}
 function examples(s){const p=Array.from(s.matchAll(/^example\b/gm),m=>m.index);return p.map((a,i)=>{const z=i+1<p.length?p[i+1]:s.indexOf("\n#print",a),x=s.slice(a+7,z),c=x.lastIndexOf(" :=");if(c<0)throw Error("audit delimiter");return{...splitHT(x.slice(0,c)),proof:x.slice(c+3).trim()};});}
 const s=body("source"),audit=body("audit"),map=JSON.parse(body("map"));
 const name="global_not_nine_three_nongrowing_zero_ten_departure_half_width",pn="global_not_nine_three_nongrowing_zero_ten_first_departure";
 const t=theorem(s,name),p=theorem(body("parent_source"),pn),parts=topAnd(t.type),pp=topAnd(p.type),ex=examples(audit);
 check("complete independent author input identity",()=>eq(id(I.author_input.body),I.author_input.record));
 check("all35 complete direct bodies",()=>Object.keys(P).length===35&&Object.entries(P).every(([g,w])=>g===w.record.computed_git_blob&&eq(id(w.body),w.record)));
 check("whole final author index and report",()=>eq(id(I.author_index.body),I.author_index.record)&&eq(id(I.author_review.body),I.author_review.record));
 check("fixed selected source and audit",()=>A.roles.source==="d000885328bebf1f5be8f1580e7479c99e7a56f0"&&A.roles.audit==="fc46f729f2f93784ce0b6fe3739288d5ebe2d67d");
 check("literal original8",()=>t.header===p.header&&t.header===map.original_header.trim()&&args(t.header)===8);
 check("entire parent is first conjunct",()=>deparen(parts[0])===p.type&&t.proof.includes("refine ⟨hParent,?_⟩"));
 check("exact existing consequence plus halfwidth",()=>parts[1]===pp[1]+" ∧\n        2*j+3≤L");
 check("one parent theorem call",()=>t.proof.split(pn).length-1===1&&t.proof.includes(pn+"\n    t ell W d e g hCommon hK3"));
 check("same original9 returned operands",()=>t.proof.includes("intro p L hHistory hEleven hcU hcT hcR hZero hGTen")&&t.proof.includes("hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen"));
 check("same full witness tuple plus half bound",()=>{const m=/obtain ⟨([\s\S]*?)⟩ :=\n    hParent\.2/.exec(t.proof),a=t.proof.lastIndexOf("exact ⟨"),z=t.proof.indexOf("⟩",a);if(!m||a<0||z<0)return false;return t.proof.slice(a+7,z).replace(/\s+/g,"")===m[1].replace(/\s+/g,"")+",hHalf";});
 check("two full imported audits",()=>ex.length===2);
 check("full8 type and application",()=>ex[0].header===t.header&&ex[0].type===t.type&&ex[0].proof===name+" t ell W d e g hCommon hK3");
 check("full17 exact binders",()=>ex[1].header===t.header+"\n"+map.full_selected_binders&&args(ex[1].header)===17);
 check("full17 complete witness result",()=>ex[1].type===parts[1].slice(parts[1].indexOf("∃ (a : Nat→Nat)")).trim());
 check("full17 projection application",()=>ex[1].proof==="("+name+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero hGTen");
 check("audit import and complete axiom query",()=>audit.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenDepartureHalfWidth\n")&&audit.includes("#print axioms "+name));
 for(const c of map.literal_copies)check("literal copied declaration:"+c.name,()=>priv(s,c.name)===c.body&&priv(P[c.donor].body,c.name)===c.body);
 check("17 assessed new helpers and four copies",()=>I.manual.new_helper_assessments.length===17&&map.literal_copies.length===4&&I.manual.new_helper_assessments.every(x=>s.includes("private theorem "+x.helper)));
 check("unchanged original history width orientation",()=>body("global_parent").includes("(iterPairs u L 3).1 = W")&&t.proof.includes("have hWL : W=L := hWidth.symm.trans hWidthZero"));
 check("same actual canonical predecessor",()=>t.proof.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a N ha")&&t.proof.includes("change ∀ k, k<L → nextColumns A N k=u k at hActualMap"));
 check("admitted positive offset6 exact inlet",()=>t.proof.includes("physical_matched_growing_offset A N 1 1 6 1 hA")&&body("IncomingOffsetExistingFull14").includes("(hOffset : 1≤c ∧ c≤8)")&&t.proof.includes("((hActualMap 1 (index_one_lt L hL3)).trans hU1) (by decide)"));
 check("actual A mirror and full earlier prefix",()=>t.proof.includes("(hA.2.2.2.1 j hRoom.2.1) hAHigh hAHead.1 hAOne hATwo hAThree")&&t.proof.includes("(fun k hk hj => (hPrefix k hk hj).2.2.2.2)"));
 check("central tuple uses existing ten rows",()=>t.proof.includes("rw [hBackU,hBackT,hBackR] at hCentralRows")&&t.proof.includes("half_central_row (u j) (T u L j) (R u L j) (G j) hCentralRows hGNot3"));
 check("entry width and exact E map",()=>body("entry").includes("incoming_width : W + 1 = L")&&t.proof.includes("have hEll : L+1=ell := hfull.previous.original.entry.incoming_width")&&t.proof.includes("hfull.previous.original.entry.incoming_columns"));
 check("G symmetry and next two low bits",()=>t.proof.includes("have hs := hG.2.2.2.1 j hRoom.2.2")&&t.proof.includes("rw [hGJ,hGL]")&&t.proof.includes("rw [hGNext,hGLNext]"));
 check("G central reflected bits retain exact indices",()=>t.proof.includes("change carry G (L-j)=1")&&t.proof.includes("change carry G (L-(j+1))=1")&&t.proof.includes("exact hGLSecond")&&t.proof.includes("exact hGLNext"));
 check("growing E equation retains current carry",()=>t.proof.includes("G (j+1)+G j+carry G (j+1)+backCarry G L (j+1) at hENextEquation")&&t.proof.includes("rw [hGLSecond,hGBCurrent,hGNext,hGJ,hGLNext,hGBNext] at hENextEquation"));
 check("actual guard and central mirror",()=>body("profiled_frontier").includes("(carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i))")&&t.proof.includes("(hProfile.three (by rfl) (j+1) hNextEll).1")&&t.proof.includes("rw [half_center_e_mirror L ell j hEll hCenter] at hGuardNext"));
 check("coefficient4 zero-first-inlet contradiction",()=>t.proof.includes("rw [hENext,hELNext] at hGuardNext")&&t.proof.includes("(by simpa only [Nat.zero_add] using hGuardNext)")&&priv(s,"half_guard_four").includes("¬ DoubleLowGuard 4 0 v"));
 check("no public solver or new least induction",()=>!t.proof.includes("omega")&&!s.includes("induction ")&&!s.includes("Nat.find"));
 const inv=JSON.parse(body("inverse"));
 check("complete two-file creation counts",()=>inv.pair_count===2&&inv.stage_count===2&&inv.position_count===2&&inv.whole_body_count===3&&Object.values(inv.pool).every(w=>eq(id(w.body),w.record)));
 for(const q of inv.pairs){
  check("creation both directions:"+q.role,()=>{const before=inv.pool[q.before.computed_git_blob].body,after=inv.pool[q.after.computed_git_blob].body,z=q.stages[0],r=q.reverse[0];return q.stages.length===1&&q.reverse.length===1&&z.at_utf8===0&&z.delete===before&&z.insert===after&&r.at_utf8===0&&r.delete===after&&r.insert===before;});
 }
 check("author46 history retained without replay",()=>{const r=JSON.parse(I.author_review.body);return r.source_comparison.entries===1&&r.source_comparison.passed===46&&r.source_comparison.failed===0&&r.source_comparison.errors===0;});
 check("late parent closure selects exact f6e/ecbb",()=>{const r=JSON.parse(body("parent_late_peer_review"));return r.selected.source.computed_git_blob===A.roles.parent_source&&r.selected.audit.computed_git_blob===A.roles.parent_audit;});
 const failed=out.filter(x=>!x.pass);return{schema:"p196-zero-ten-half-width-independent433-checks-v1",status:failed.length?"FAIL_BOUNDED_SOURCE_COMPARISON":"PASS_BOUNDED_SOURCE_COMPARISON_NATIVE_UNRUN",counts:{total:out.length,passed:out.length-failed.length,failed:failed.length},observations:out,failures:failed,execution:{new_independent_comparisons:1,author_replay:0,ancestor_replay:0,native:0,finite_enumeration:0}};
}