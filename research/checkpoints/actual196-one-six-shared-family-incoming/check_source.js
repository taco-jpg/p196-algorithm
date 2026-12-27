function checkSharedFamily(I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=I.source,A=I.audit;
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],full:s.slice(m.index,end).trimEnd()+"\n",start:m.index};});};
 const ds=decls(S),donor=decls(I.donor_source),publics=ds.filter(x=>!x.private);
 const actualRaw=publics.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":=")));
 const ex=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 add("source exact bound",H(S).git_blob===I.source_pin.git_blob&&H(S).bytes===36265);
 add("audit exact bound",H(A).git_blob===I.audit_pin.git_blob&&H(A).bytes===23088);
 add("three exact endpoint names",same(publics.map(d=>d.name),I.names));
 add("whole source types equal saved",same(actualRaw,I.raw_types));
 add("whole imported types equal source",same(ex,I.raw_types));
 add("full raw bytes1143/3221/17633",same(actualRaw.map(x=>H(x).bytes),[1143,3221,17633]));
 for(let i=0;i<3;i++){
  const head=actualRaw[i].slice(0,actualRaw[i].indexOf(i===2?" :\n    16 ≤":" :\n    (k-"));
  const binders=[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  add("all explicit binders and callers "+i,same(binders,I.callers[i])&&A.includes("exact "+I.module+"."+I.names[i]+" "+I.callers[i].join(" ")));
 }
 add("no unproved commands",![S,A].some(s=>/\b(sorry|admit|axiom|native_decide|run_tac|unsafe|implemented_by)\b/.test(s)));
 add("strict source/audit options",[S,A].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")));
 add("exact axiom print inventories",[S,A].every(s=>same(s.match(/^#print axioms .+$/gm),I.names.map(n=>"#print axioms "+I.module+"."+n))));
 for(const n of I.helper_names)add("literal private donor "+n,ds.find(d=>d.name===n)?.full===donor.find(d=>d.name===n)?.full);
 const packages=[I.type_extension.root_parent,I.type_extension.full_parent];
 for(let i=0;i<2;i++){
  const p=packages[i];let f=p.raw_type,ok=true;for(const fr of p.frames){ok=ok&&f.split(fr.before).length===2;f=f.replace(fr.before,fr.after);}
  add("complete parent forward frames "+i,ok&&f===p.new_raw_type&&f===actualRaw[i+1]);
  for(const fr of [...p.frames].reverse()){ok=ok&&f.split(fr.after).length===2;f=f.replace(fr.after,fr.before);}
  add("complete parent inverse frames "+i,ok&&f===p.raw_type);
 }
 add("old Root complete type literal",I.root_source.includes("theorem "+packages[0].theorem+packages[0].raw_type+":="));
 add("old B complete type literal",I.full_parent_source.includes("theorem "+packages[1].theorem+packages[1].raw_type+":="));
 const generic=publics[0].full,root=publics[1].full,full=publics[2].full;
 add("actual generic predecessor",generic.includes("actual_predecessor k W d hk hcanon hW")&&generic.includes("hcanE,haE,hg,hnextE,hjoinE"));
 add("NG excluded by exact head1 API",S.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng"));
 add("both family bits are quantified",actualRaw[0].includes("(k W h : Nat)")&&actualRaw[0].includes("(hh : h ≤ 1)")&&actualRaw[0].includes("[10,5+9*a,5+h+9*b,9+9*c]"));
 add("generic carry constraints complete",actualRaw[0].includes("a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧ b ≤ c ∧ t ≤ c")&&actualRaw[0].includes("= [0,1,a,b,c]")&&actualRaw[0].includes("= [1,a,b,c,t]"));
 add("Root endpoint consumed on SAME inputs",root.includes("TwoThirteenThreeTwelveIncoming.actual196_ten_twelve_sixteen_nine_clock_frontier\n      k W d hcanon hW h0 h1 h2 h3"));
 add("Root SAME r with h1",root.includes("(k-3) W 1 r hcanR hW (by decide) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2"));
 add("B parent consumed on SAME inputs",full.includes("FiveSixFourZeroSameHistoryBridge.actual196_two_fourteen_fourteen_low_third_same_history_bridge\n      k W d hcanon hW h0 h1 h2 h3"));
 add("v0 attachment exact u0 guard",full.includes("intro hu01")&&full.includes("(k-7) (W-3) e0 hcanE0 (by omega) he.1")&&actualRaw[2].includes("(u0 = 1 →"));
 add("v1 attachment exact bE guard",full.includes(":= hbridgeF hbE0")&&full.includes("(k-10) (L-1) 0 hF hcanH (by omega) (by decide)"));
 add("all old outer payload returned",full.includes("refine ⟨hk16,hW11,p,q,r,v,h,t,hv,hh,ht,?_,?_,hrest⟩"));
 add("whole old growing alternative retained",full.includes("exact Or.inr hgA"));
 add("v0 actual clock eleven and width four",actualRaw[2].includes("Canonical (orbit 196 (k-11)) jZ (W-4)")&&actualRaw[2].includes("nextColumns (columnSum jZ (W-4)) (W-4) i = columnSum hZ (W-3) i"));
 add("v1 actual clock eleven and retained L join",actualRaw[2].includes("Canonical (orbit 196 (k-11)) jH (L-2)")&&actualRaw[2].includes("L = (W-2)")&&actualRaw[2].includes("nextColumns (columnSum jH (L-2)) (L-2) i = columnSum hF (L-1) i"));
 add("three explicit Nat subtraction transports",(S.match(/simpa only \[Nat.sub_sub,Nat.reduceAdd\] using hs/g)||[]).length===3);
 const balance=s=>{let d=0;for(const c of s){if(c==="(")d++;if(c===")")d--;if(d<0)return false;}return d===0;};
 add("all full statement parentheses balance",actualRaw.every(balance));
 let second=true,third0=true,fourth0=true;
 for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){
  if(a===Math.floor((x+b)/10)&&6===(x+1)%10+(10+a)%10)second&&=x===5+9*a;
  for(let c=0;c<2;c++)if(b===Math.floor((x+c)/10)&&10===(x+a)%10+(5+9*a+b)%10)third0&&=x===5+9*b;
 }
 for(let x=0;x<=18;x++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let t=0;t<2;t++)
  if(c===Math.floor((x+t)/10)&&14===(x+b)%10+(5+9*b+c)%10)fourth0&&=x===9+9*c&&b<=c&&t<=c;
 add("new second scalar necessity",second);add("new h0 third scalar necessity",third0);add("new h0 fourth scalar necessity",fourth0);
 const rootRows=JSON.parse(I.root_local_evidence).layers[1][0].growing;
 add("whole Root h1 records reused literally",same(rootRows,I.scalar_evidence.h1.rows)&&H(I.root_local_evidence).git_blob===I.scalar_evidence.h1.origin.git_blob&&I.scalar_evidence.h1_new_census_executions===0);
 for(const h of [0,1]){
  const rows=I.scalar_evidence["h"+h].rows,target=[1,6,10+h,14+h];
  add("ten retained algebraic forms h"+h,rows.length===10);
  add("all retained local equations h"+h,rows.every(r=>{
   const p=r.prefix,l=r.low,u=r.high;
   return p.every(x=>0<=x&&x<=18)&&l[0]===0&&u[0]===1&&target[0]+10*l[1]===p[0]+1&&
    p.every((x,i)=>l[i+1]===Math.floor((x+l[i])/10)&&u[i]===Math.floor((x+u[i+1])/10))&&
    [1,2,3].every(i=>target[i]===(p[i]+l[i])%10+(p[i-1]+u[i])%10);
  }));
  add("retained records fit exact generic constraints h"+h,rows.every(r=>{
   const [_,a,b,c,t]=r.high;return a<=1&&b<=1&&c<=1&&t<=1&&b<=c&&t<=c&&same(r.prefix,[10,5+9*a,5+h+9*b,9+9*c])&&same(r.low,[0,1,a,b,c]);
  }));
 }
 add("Root genuine review correctly separate",I.root_genuine_report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&I.root_genuine_report.checks_passed===91&&I.root_genuine_report.native_acceptance===false);
 add("pending source status preserved",I.native_acceptance===false&&I.suppliers.filter(x=>["h0_full_parent","root_h1_bridge","private_utility_donor"].includes(x.kind)).every(x=>x.native_acceptance===false));
 return{checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_acceptance:false,h1_new_census_executions:0};
}