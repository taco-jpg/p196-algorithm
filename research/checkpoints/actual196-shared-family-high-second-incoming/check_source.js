function checkHighSecondIncoming(I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=I.source,A=I.audit;
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],full:s.slice(m.index,end).trimEnd()+"\n"};});};
 const ds=decls(S),pd=decls(I.parent_source),ps=ds.filter(d=>!d.private);
 const raw=ps.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":="))),examples=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 add("exact full source",H(S).bytes===35295&&same(H(S),I.source_pin));
 add("exact full audit",H(A).bytes===21330&&same(H(A),I.audit_pin));
 const API=JSON.parse(I.api_file);
 add("complete API file hash",same(H(I.api_file),I.api_pin));
 for(const key of ["raw_public_types","raw_expanded_types"])add("complete "+key,same(Object.values(API[key]),raw));
 for(const key of ["full_public_types","full_expanded_types"])add("complete "+key,same(Object.values(API[key]),raw.map(x=>x.trim())));
 add("API caller order exact",same(Object.values(API.argument_order),I.callers));
 add("two named public endpoints",same(ps.map(d=>d.name),I.names));
 add("all complete source/audit types",same(raw,I.raw_types)&&same(raw,examples));
 add("full raw bytes1090/19650",same(raw.map(x=>H(x).bytes),[1090,19650]));
 for(let i=0;i<2;i++){
  const head=raw[i].slice(0,raw[i].indexOf(" :\n")),args=[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  add("complete explicit caller "+i,same(args,I.callers[i])&&A.includes("exact "+I.module+"."+I.names[i]+" "+args.join(" ")));
 }
 add("source imports exact selector parent",S.startsWith("import P196.Actual196NongrowthAdjacency.OneSixSharedFamilySelector\n"));
 add("no unresolved or untrusted commands",![S,A].some(s=>/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|run_tac)\b/.test(s)));
 add("strict options",[S,A].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")));
 for(const n of I.helper_names)add("literal inherited helper "+n,ds.find(d=>d.name===n)?.full===pd.find(d=>d.name===n)?.full);
 const parent=pd.find(d=>d.name==="actual196_two_fourteen_fourteen_shared_family_selected");
 const parentRaw=parent.full.slice(("theorem "+parent.name).length,parent.full.indexOf(":="));
 add("full parent raw exact",parentRaw===I.type_extension.parent_complete_raw_type&&H(parentRaw).bytes===17682);
 add("new full raw exact",raw[1]===I.type_extension.new_complete_raw_type);
 let fwd=parentRaw;for(const f of I.type_extension.frames){add("unique forward frame "+f.id,fwd.split(f.before).length===2);fwd=fwd.replace(f.before,f.after);}
 add("complete forward type extension",fwd===raw[1]);
 let inv=raw[1];for(const f of [...I.type_extension.frames].reverse()){add("unique inverse frame "+f.id,inv.split(f.after).length===2);inv=inv.replace(f.after,f.before);}
 add("complete parent recovered",inv===parentRaw);
 add("exact two984-byte insertions",same(I.type_extension.frames.map(f=>H(f.after).bytes-H(f.before).bytes),[984,984]));
 add("growing alternative retained",ps[1].full.includes("exact Or.inr hgA"));
 add("p/q/r complete remainder retained",ps[1].full.includes("hrest⟩")&&ps[1].full.includes("hselectorJ,?_⟩"));
 add("generic actual selector used on same word",ps[0].full.includes("k W h 1 b c d hcanon")&&ps[0].full.includes("actual_predecessor k W d hk hcanon hW"));
 add("nongrowth width equality retained",ps[0].full.includes("simpa only [nextWidth,if_pos hng] using hnextF"));
 add("both actual j clocks retained",ps[1].full.includes("(k-11) (W-4) 1 bZ cZ jZ hcanJ")&&ps[1].full.includes("(k-11) (L-2) 0 bH cH jH hcanJ"));
 add("exact repeated clock transport",ps[1].full.split("have hclock : (k-11)-1 = k-12 := by omega").length===3);
 add("both fresh histories in full type",raw[1].includes("Canonical (orbit 196 (k-12)) mZ (W-4)")&&raw[1].includes("Canonical (orbit 196 (k-12)) mH (L-2)"));
 add("both carry4 bits retained",raw[1].includes("jMZ ≤ 1-1-bZ")&&raw[1].includes("jMH ≤ 1-0-bH"));
 add("boundary counterexample in Lean",S.includes("NgCell 9 0 1 9 0 1 ∧ NgCell 14 0 1 9 1 1 := by decide"));
 add("complete accepted Foundation pin",same(H(I.foundation_source),I.foundation_pin.hash));
 add("complete parent source pin",same(H(I.parent_source),I.parent_pin.source));
 add("complete parent audit pin",same(H(I.parent_audit),I.parent_pin.audit));
 const ng=(x,lo,hi,y,a,r)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+r)/10)&&y+10*(a+hi)===2*x+lo+r;
 let thirdBad=[],fourthBad=[],thirdCount=0,fourthCount=0,heads=[];
 for(let h=0;h<2;h++)for(let b=0;b<2;b++)if(h+b<=1){
  const s=1-h-b;
  for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let r=0;r<2;r++)if(ng(x,0,0,5+h+9*b,a,r)){
   thirdCount++;if(x!==2+h+5*b||a!==0||r!==s)thirdBad.push([x,h,b,a,r]);
  }
  for(let c=0;c<2;c++)if(s+c<=1)for(let x=0;x<=18;x++)for(let j=0;j<2;j++)for(let r=0;r<2;r++)if(ng(x,0,s,9+9*c,j,r)){
   fourthCount++;if(x!==4+5*c+5*s+5*j||j>s||r!==1-c)fourthBad.push([x,h,b,c,j,r]);
  }
 }
 add("third scalar all bounded premises",thirdCount===3&&thirdBad.length===0);
 add("fourth scalar all bounded premises including boundary",fourthCount===6&&fourthBad.length===0);
 for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let r=0;r<2;r++)if(10+10*a===x+1&&Math.floor((x+r)/10)===1)heads.push([x,a,r]);
 add("growing head10 is9/0/1",same(heads,[[9,0,1]]));
 add("growing second always at most9",Array.from({length:19},(_,x)=>x%10+(9+1)%10).every(x=>x<=9));
 add("both fourth boundary cells valid",ng(9,0,1,9,0,1)&&ng(14,0,1,9,1,1));
 const rows=[];
 for(let h=0;h<2;h++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)if(b<=c&&(h!==0||c===b)&&(h!==1||b===0)){
  const s=1-h-b,third=[],fourth=[];
  for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let r=0;r<2;r++){
   if(ng(x,0,0,5+h+9*b,a,r))third.push([x,a,r]);
   if(ng(x,0,s,9+9*c,a,r))fourth.push([x,a,r]);
  }
  rows.push({h,b,c,s,third_candidates:third,fourth_candidates:fourth,source_profiles:fourth.map(([x,j,r])=>({prefix:[5,7,2+h+5*b,x],low:[0,0,0,0,j],high:[0,0,0,s,r]}))});
 }
 add("complete scalar rows reproduce",same(rows,I.scalar_evidence.rows));
 add("four guards retain five profiles",rows.length===4&&rows.reduce((n,r)=>n+r.source_profiles.length,0)===5);
 add("rejected stronger draft preserved as correction",I.scalar_evidence.prepublication_correction.source_committed_before_correction===false&&I.scalar_evidence.prepublication_correction.counterexamples.length===2);
 add("native and source-only status explicit",I.native_acceptance===false&&I.parent_pin.native_acceptance===false&&I.scalar_evidence.native_acceptance===false);
 add("no graph census or actual occurrence inference",I.scalar_evidence.no_graph_census===true&&I.scalar_evidence.asserts_orbit196_occurrence===false);
 return{checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_acceptance:false,new_census_executions:0};
}
