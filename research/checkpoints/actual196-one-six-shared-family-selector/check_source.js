function checkFamilySelector(I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=I.source,A=I.audit;
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],full:s.slice(m.index,end).trimEnd()+"\n"};});};
 const ds=decls(S),dd=decls(I.donor_source),ps=ds.filter(d=>!d.private);
 const raw=ps.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":="))),examples=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 add("exact full source",H(S).bytes===31808&&H(S).git_blob===I.source_pin.git_blob);
 add("exact full audit",H(A).bytes===19843&&H(A).git_blob===I.audit_pin.git_blob);
 add("four named public endpoints",same(ps.map(d=>d.name),I.names));
 add("all complete source/audit types",same(raw,I.raw_types)&&same(raw,examples));
 add("full raw bytes213/228/378/17682",same(raw.map(x=>H(x).bytes),[213,228,378,17682]));
 for(let i=0;i<4;i++){
  const head=raw[i].slice(0,raw[i].indexOf(" :\n")),args=[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  add("complete explicit caller "+i,same(args,I.callers[i])&&A.includes("exact "+I.module+"."+I.names[i]+" "+args.join(" ")));
 }
 add("source imports exact parent",S.startsWith("import P196.Actual196NongrowthAdjacency.OneSixSharedFamilyIncoming\n"));
 add("no unresolved or untrusted commands",![S,A].some(s=>/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|run_tac)\b/.test(s)));
 add("strict options",[S,A].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")));
 add("four exact source/audit axiom prints",[S,A].every(s=>same(s.match(/^#print axioms .+$/gm),I.names.map(n=>"#print axioms "+I.module+"."+n))));
 for(const n of I.helper_names)add("whole literal donor "+n,ds.find(d=>d.name===n)?.full===dd.find(d=>d.name===n)?.full);
 const T=I.type_extension;let f=T.parent.raw_type,ok=true;
 for(const fr of T.frames){ok&&=f.split(fr.before).length===2;f=f.replace(fr.before,fr.after);}
 add("whole parent forward frame",ok&&f===raw[3]&&f===T.current_raw_type);
 for(const fr of [...T.frames].reverse()){ok&&=f.split(fr.after).length===2;f=f.replace(fr.after,fr.before);}
 add("whole parent inverse frame",ok&&f===T.parent.raw_type);
 add("exact49-byte extension in24/25 frames",H(raw[3]).bytes-H(f).bytes===49&&same(T.frames.map(fr=>H(fr.after).bytes-H(fr.before).bytes),[24,25]));
 add("parent type literal",I.parent_source.includes("theorem "+T.parent.theorem+f+":="));
 add("Foundation source exact",H(I.foundation_source).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 const physical=ps[0].full,actual=ps[1].full,selector=ps[2].full,full=ps[3].full;
 add("uniform odd third premise",raw[0].includes("nextColumns p L 2 % 2 = 1")&&raw[0].includes("nextColumns p L 3 = 18"));
 add("NG third parity retained",physical.includes("ng_zero_zero _ (nextColumns p L 2) _ _")&&physical.includes("simpa only [Nat.reduceAdd,h2] using hh3"));
 add("NG terminal impossible cell explicit",physical.includes("ng_cell p L 3 0 1 18"));
 add("growing head9 and second bound explicit",physical.includes("have hp0 : p 0 = 9")&&physical.includes("have hl1 : carry p 1 = 0")&&physical.includes("have hh1 : carry p (L-1) = 1")&&physical.includes("Nat.mod_lt"));
 add("actual W4 reflection boundary",raw[1].includes("(hW : 4 ≤ W)")&&actual.includes("have hW4 : W = 4")&&actual.includes("ha.2.2.2.1 0 ha.1")&&actual.includes("have hi : W-1-0 = 3"));
 add("actual immediate canonical predecessor",actual.includes("actual_predecessor k W d hk hcanon hW5")&&actual.includes("((hjoinP 3 (by omega)).trans h3)"));
 add("generic selector uses SAME actual row",selector.includes("actual196_no_ten_fourteen_odd_eighteen k W d hcanon hW h0"));
 add("generic restriction exact",raw[2].includes("(a = 1 → h = 0 → c = b) ∧ (a = 1 → h = 1 → b = 0)"));
 add("full exact parent call",full.includes("OneSixSharedFamilyIncoming.actual196_two_fourteen_fourteen_shared_family_frontier\n      k W d hcanon hW h0 h1 h2 h3"));
 add("full old outer payload retained",full.includes("refine ⟨hk16,hW11,p,q,r,v,h,t,hv,hh,ht,?_,?_,hrest⟩"));
 add("SAME v0 jZ actual clock and selector",full.includes("(k-11) (W-4) 1 uZ bZ cZ jZ hcanJ (by omega)")&&raw[3].includes("(uZ = 1 → bZ = 0)"));
 add("SAME v1 jH actual clock and selector",full.includes("(k-11) (L-2) 0 uH bH cH jH hcanJ (by omega)")&&raw[3].includes("(uH = 1 → cH = bH)"));
 add("whole old growing alternative retained",full.includes("exact Or.inr hgA"));
 let ngBad=[],thirdBad=[],heads=[];
 for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){
  if(a===Math.floor(x/10)&&1===Math.floor((x+b)/10)&&18+10*(a+1)===2*x+b)ngBad.push([x,a,b]);
  if(a===Math.floor(x/10)&&0===Math.floor((x+b)/10)){
   const y=2*x+b-10*a;if(y%2===1&&(a!==0||b!==1))thirdBad.push([x,a,b,y]);
  }
  if(10+10*a===x+1&&Math.floor((x+b)/10)===1)heads.push([x,a,b]);
 }
 add("new NG18 cell has no solution",ngBad.length===0);
 add("odd zero-zero cell forces carry0/1",thirdBad.length===0);
 add("growing10 head exact9/0/1",same(heads,[[9,0,1]]));
 add("growing second14 excluded by mod bound",Array.from({length:19},(_,x)=>x%10+(9+1)%10).every(x=>x<=9));
 let bad0=[],bad1=[];
 for(let h=0;h<2;h++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)if(b<=c&&!(a===1&&c===1&&(5+h+9*b)%2===1)){
  if(a===1&&h===0&&c!==b)bad0.push([h,a,b,c]);
  if(a===1&&h===1&&b!==0)bad1.push([h,a,b,c]);
 }
 add("binary consequences exact",bad0.length===0&&bad1.length===0);
 for(const h of [0,1]){
  const E=I.scalar_evidence.filtered[h],old=I.parent_scalar_evidence["h"+h].rows;
  const keep=old.filter(r=>{const [_,a,b,c]=r.high;return a!==1||(h===0?c===b:b===0);});
  const drop=old.filter(r=>{const [_,a,b,c]=r.high;return a===1&&(h===0?c!==b:b!==0);});
  add("exact old records reused h"+h,same(E.old_rows,old));
  add("existing ten forms filter to eight h"+h,same(keep,E.retained)&&same(drop,E.excluded)&&keep.length===8&&drop.length===2);
  add("excluded prefix exact h"+h,drop.every(r=>same(r.prefix,[10,14,h===0?5:15,18])));
 }
 add("no new census and native pending",I.scalar_evidence.new_census_executions===0&&I.native_acceptance===false&&I.suppliers.filter(s=>s.kind!=="Foundation").every(s=>s.native_acceptance===false));
 return{checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_acceptance:false,new_census_executions:0};
}