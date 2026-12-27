function checkFiveSevenIncoming(I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=I.source,A=I.audit;
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],full:s.slice(m.index,end).trimEnd()+"\n"};});};
 const ds=decls(S),pd=decls(I.parent_source),ps=ds.filter(d=>!d.private);
 const raw=ps.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":="))),examples=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 add("exact full source",H(S).bytes===45031&&same(H(S),I.source_pin));
 add("exact full audit",H(A).bytes===25656&&same(H(A),I.audit_pin));
 const API=JSON.parse(I.api_file);
 add("complete API file hash",same(H(I.api_file),I.api_pin));
 for(const key of ["raw_public_types","raw_expanded_types"])add("complete "+key,same(Object.values(API[key]),raw));
 for(const key of ["full_public_types","full_expanded_types"])add("complete "+key,same(Object.values(API[key]),raw.map(x=>x.trim())));
 add("API caller order exact",same(Object.values(API.argument_order),I.callers));
 add("two named public endpoints",same(ps.map(d=>d.name),I.names));
 add("all complete source/audit types",same(raw,I.raw_types)&&same(raw,examples));
 add("full raw bytes1932/23120",same(raw.map(x=>H(x).bytes),[1932,23120]));
 for(let i=0;i<2;i++){
  const head=raw[i].slice(0,raw[i].indexOf(" :\n")),args=[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  add("complete explicit caller "+i,same(args,I.callers[i])&&A.includes("exact "+I.module+"."+I.names[i]+" "+args.join(" ")));
 }
 add("source imports exact five-seven parent",S.startsWith("import P196.Actual196NongrowthAdjacency.SharedFamilyHighSecondIncoming\n"));
 add("no unresolved or untrusted commands",![S,A].some(s=>/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|run_tac)\b/.test(s)));
 add("strict options",[S,A].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")));
 for(const n of I.helper_names)add("literal inherited helper "+n,ds.find(d=>d.name===n)?.full===pd.find(d=>d.name===n)?.full);
 const parent=pd.find(d=>d.name==="actual196_two_fourteen_fourteen_shared_high_second_frontier");
 const parentRaw=parent.full.slice(("theorem "+parent.name).length,parent.full.indexOf(":="));
 add("full parent raw exact",parentRaw===I.type_extension.parent_complete_raw_type&&H(parentRaw).bytes===19650);
 add("new full raw exact",raw[1]===I.type_extension.new_complete_raw_type);
 let fwd=parentRaw;for(const f of I.type_extension.frames){add("unique forward frame "+f.id,fwd.split(f.before).length===2);fwd=fwd.replace(f.before,f.after);}
 add("complete forward type extension",fwd===raw[1]);
 let inv=raw[1];for(const f of [...I.type_extension.frames].reverse()){add("unique inverse frame "+f.id,inv.split(f.after).length===2);inv=inv.replace(f.after,f.before);}
 add("complete parent recovered",inv===parentRaw);
 add("exact two1735-byte insertions",same(I.type_extension.frames.map(f=>H(f.after).bytes-H(f.before).bytes),[1735,1735]));
 const dd=decls(I.helper_donor_source);
 for(const n of I.extra_helper_names)add("literal extra helper "+n,ds.find(d=>d.name===n)?.full===dd.find(d=>d.name===n)?.full);
 add("same actual predecessor selected before split",ps[0].full.includes("actual_predecessor k W d hk hcanon hW")&&ps[0].full.indexOf("actual_predecessor")<ps[0].full.indexOf("by_cases hng"));
 add("both width alternatives",ps[0].full.includes("if_pos hng")&&ps[0].full.includes("if_neg hng"));
 add("both exact branches",ps[0].full.includes("exact Or.inl ⟨hng,hLW")&&ps[0].full.includes("exact Or.inr ⟨hg,hLW,hj0"));
 add("NG boundary bit",raw[0].includes("(1-h-b) ≤ q ∧ q ≤ (1-h-b)+c")&&raw[0].includes("[0,0,1,1,q]"));
 add("G correlated ports",raw[0].includes("j = 0 ∧")&&raw[0].includes("v ≤ a ∧ v ≤ w ∧ t ≤ w"));
 add("parent remainder retained",ps[1].full.includes("exact Or.inr hgA")&&ps[1].full.includes("hrest⟩"));
 add("same mZ/mH callers",ps[1].full.includes("(k-12) (W-4) 1 bZ cZ jMZ mZ hcanM")&&ps[1].full.includes("(k-12) (L-2) 0 bH cH jMH mH hcanM"));
 add("both exact clock transports",ps[1].full.split("have hclock : (k-12)-1 = k-13 := by omega").length===3);
 add("actual canonical nZ/nH",raw[1].includes("Canonical (orbit 196 (k-13)) nZ NZ")&&raw[1].includes("Canonical (orbit 196 (k-13)) nH NH"));
 add("complete Foundation",same(H(I.foundation_source),I.foundation_pin.hash));
 add("complete parent pair",same(H(I.parent_source),I.parent_pin.source)&&same(H(I.parent_audit),I.parent_pin.audit));
 add("complete extra donor",same(H(I.helper_donor_source),I.helper_donor_pin.hash));
 const ng=(x,lo,hi,y,a,r)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+r)/10)&&y+10*(a+hi)===2*x+lo+r;
 const out={ng_second:{premises:0,bad:[]},ng_third:{premises:0,bad:[]},ng_fourth:{premises:0,bad:[]},g_second:{premises:0,bad:[]},g_third:{premises:0,bad:[]},g_fourth:{premises:0,bad:[]}};
 for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let r=0;r<2;r++)if(ng(x,0,1,7,a,r)){out.ng_second.premises++;if(x!==13||a!==1||r!==1)out.ng_second.bad.push([x,a,r]);}
 for(let h=0;h<2;h++)for(let b=0;b<2;b++)if(h+b<=1)for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let r=0;r<2;r++)if(ng(x,1,1,2+h+5*b,a,r)){out.ng_third.premises++;if(x!==10+h+3*b||a!==1||r!==1-h-b)out.ng_third.bad.push([h,b,x,a,r]);}
 for(let h=0;h<2;h++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let j=0;j<2;j++){const s=1-h-b;if(h+b>1||b>c||s+c>1||j>s)continue;for(let x=0;x<=18;x++)for(let q=0;q<2;q++)for(let r=0;r<2;r++)if(ng(x,1,s,4+5*c+5*s+5*j,q,r)){out.ng_fourth.premises++;if(x!==1+3*c+8*s+2*j+5*q||s>q||q>s+c||r!==1-c-s+j)out.ng_fourth.bad.push([h,b,c,j,x,q,r]);}}
 for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(a===Math.floor((x+b)/10)&&7===(x+1)%10+(14+a)%10){out.g_second.premises++;if(x!==2+9*a)out.g_second.bad.push([x,a,b]);}
 for(let h=0;h<2;h++)for(let b=0;b<2;b++)if(h+b<=1)for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let v=0;v<2;v++)for(let w=0;w<2;w++)if(v===Math.floor((x+w)/10)&&2+h+5*b===(x+a)%10+(2+9*a+v)%10){out.g_third.premises++;if(x!==h+5*b+9*v||((h===0&&b===0)&&(v>a||v>w))||Math.floor((x+a)/10)!==v)out.g_third.bad.push([h,b,x,a,v,w]);}
 for(let h=0;h<2;h++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let j=0;j<2;j++){const s=1-h-b;if(h+b>1||b>c||s+c>1||j>s)continue;for(let x=0;x<=18;x++)for(let v=0;v<2;v++)for(let w=0;w<2;w++)for(let t=0;t<2;t++){if(h===0&&b===0&&v>w)continue;if(w===Math.floor((x+t)/10)&&4+5*c+5*s+5*j===(x+v)%10+(h+5*b+9*v+w)%10){out.g_fourth.premises++;if(j!==0||x!==4+5*c+5*s-(h+5*b)+9*w||Math.floor((x+v)/10)!==w||(h===0&&b===0&&t>w))out.g_fourth.bad.push([h,b,c,j,x,v,w,t]);}}}
 for(const key of Object.keys(out))add("complete bounded scalar "+key,out[key].bad.length===0&&same(out[key],I.scalar_evidence.scalars[key]));
 add("scalar premise counts exact",same(Object.values(out).map(x=>x.premises),[1,3,7,4,21,29]));
 const p=I.existing_witness.rows[1],f=I.existing_witness.rows[2];
 add("existing concrete growing witness retained",same(p.columns.slice(0,4),[14,2,1,3])&&same(f.columns.slice(0,4),[5,7,3,4])&&same(p.low,[0,1,0,0,0])&&same(p.high,[1,0,0,0,0])&&p.step===f.n);
 add("source remains uncompiled",I.native_acceptance===false&&I.parent_pin.native_acceptance===false);
 add("no new graph census",I.scalar_evidence.no_graph_census===true);
 return{checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_acceptance:false,new_census_executions:0};
}
