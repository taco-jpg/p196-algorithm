function reviewActualIncomingCut(input,H){
 const checks=[],blocks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const ck=(id,p)=>{checks.push({id,pass:!!p});if(!p)throw Error(id);};
 function decls(t){const ms=[...t.matchAll(/^(private )?theorem\s+([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{let f=t.slice(m.index,i+1<ms.length?ms[i+1].index:t.length);const z=f.search(/\n(?:\/--|#print axioms|end\b)/);if(z>=0)f=f.slice(0,z);f=f.trim();const k=f.indexOf(":="),type=f.slice(0,k).trimEnd(),body=f.slice(k+2).trim();return{name:m[2],private:!!m[1],full:f,type,body,full_pin:H.pin(f),type_pin:H.pin(type),body_pin:H.pin(body)};});}
 function have(t,name){const p=t.indexOf("  have "+name+" ");if(p<0)throw Error("have "+name);let v=t.slice(p);const m=/\n  (?:have [A-Za-z_]|simpa only)/.exec(v);return(m?v.slice(0,m.index):v).trimEnd();}
 const text=input.source.text,ds=decls(text),prior=input.prior.text;
 ck("source-pin",pe(H.pin(text),input.source.pin));ck("exact-three-declarations",eq(ds.map(r=>r.name),["base_phase_lt240","caps_phase21_ten_one_six_nine_seed_impossible","caps_phase20_low_twelve_thirteen_ten_one_six_nine_excluded"]));
 ck("exact-base-helper",ds[0].full==="private theorem base_phase_lt240 (b s : Nat)\n    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤45) : b+s<240 := by\n  rcases hb with rfl | rfl | rfl <;> omega");
 ck("physical-namespace-open",text.includes("open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership JointChargeSupport\n"));
 ck("no-bypass",!/\b(?:sorry|admit|unsafe|native_decide|axiom|by_contra)\b/.test(text.replace(/^#print axioms .*$/gm,"")));
 ck("no-phase53-or-four-row-api",!/\b(?:caps_offset_terminal_profile|pairDomain|FourRow|fourRow|phase53|A45)\b/.test(text));
 ck("assembly-source",input.assembly.sections.map(r=>r.text).join("")===text);
 for(const sec of input.assembly.sections)ck("section-pin:"+sec.name,pe(H.pin(sec.text),sec.pin));
 for(const r of input.identity.records){const d=ds.find(x=>x.name===r.name);for(const k of ["full","type","body"]){ck("complete-declaration:"+r.name+":"+k,d?.[k]===r[k]);ck("declaration-pin:"+r.name+":"+k,pe(H.pin(r[k]),r[k+"_pin"]));}}
 ck("identity-three",input.identity.records.length===3);
 const generic="theorem caps_phase21_ten_one_six_nine_seed_impossible\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw12 : 12≤width)\n    (h21 : (rows.getD (b+21) []).take 12=seed)\n    (hcarry : highCarry (b+21) (rows.getD (b+21) []) 12=0)\n    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n    (h36 : (rows.getD (b+36) []).getD 4 0=13) : False";
 ck("generic-entire-type",ds[1].type===generic);
 const bind=input.assembly.original_binders.exact;
 ck("prior-full-binders",prior.includes(bind)&&pe(input.assembly.original_binders.prior_source,input.prior.pin));
 ck("original-entire-type",ds[2].type==="theorem caps_phase20_low_twelve_thirteen_ten_one_six_nine_excluded\n"+bind+" :\n    ((rows.getD (b+21) []).getD 9 0,\n      highCarry (b+21) (rows.getD (b+21) []) 10,\n      (rows.getD (b+22) []).getD 10 0,\n      (rows.getD (b+22) []).getD 11 0)≠(10,1,6,9)");
 ck("no-public-h27",!/\(h27\b/.test(ds[2].type));
 ck("crop-both-bounds",have(text,"crop")==="  have crop (s k j : Nat) (hs : s≤45) (hk : k≤width) (hj : j<k) :\n      ((Q s).take k).getD j 0=(Q s).getD j 0 := by\n    exact (retainedLowTenth% getD_take_before) (Q s) k j\n      (by rw [hlen s hs]; exact hk) hj");
 ck("exact-length-supplier",have(text,"hlen")==="  have hlen (s : Nat) (hs : s≤45) : (Q s).length=width :=\n    (caps_head_data width rows hc (b+s) (base_phase_lt240 b s hb hs)).source_length");
 const depths={21:12,22:12,23:12,24:12,25:11,26:11,27:11,28:11,29:10,30:10,31:10,32:10,33:9,34:9,35:9,36:9,37:8,38:8,39:8,40:8,41:7,42:7,43:7,44:7,45:6};
 ck("complete-depth-map",eq(input.assembly.depths,depths));
 for(let n=6;n<=11;n++)ck("width:"+n,have(text,"hw"+n)==="  have hw"+n+" : "+n+"≤width := by omega");
 for(let s=22;s<=45;s++){
  const k=depths[s],head=have(text,"head"+s),guard=have(text,"guard"+s);
  ck("head-entire:"+s,head==="  have head"+s+" : headDigit ((Q "+s+").take "+k+")∈headDomain "+s+" :=\n    actualHead "+s+" "+k+" (by decide) (by decide) hw"+k+"\n      (by rcases hb with rfl | rfl | rfl <;> decide)");
  if(s>=23){const old=have(prior,"oldGuard"+s);ck("guard-whole-inverse:"+s,guard===old.replace("oldGuard"+s,"guard"+s).replaceAll("Terminal22N12OneCoefficientRestriction.restrictionGuard","targetGuard"));blocks.push({kind:"guard",phase:s,prior:old,current:guard});}
  else ck("guard22-entire",guard==="  have guard22 : targetGuard 22 ((Q 22).take 12)=true := by\n    change (((decide (headDigit ((Q 22).take 12)∈headDomain 22) && true) && true) && true)=true\n    simpa only [Bool.and_true,decide_eq_true_eq] using head22");
  ck("boolean-full-parentheses:"+s,guard.includes("    change ((("));
 }
 const finite=new Map(input.finiteDeclarations.map(r=>[r.name,r]));
 ck("actual-initial-carry",have(text,"reach21")==="  have reach21 : (Q 21).take 12∈selectRows\n      (highCarry (b+21) (Q 21) 12) pAt21_0 pAt21_1 := by\n    rw [hcarry]\n    change (Q 21).take 12∈[seed]\n    exact List.mem_cons.mpr (Or.inl h21)");
 for(let s=21;s<=43;s+=2){const n=s+2,k=depths[s],d=depths[n],current=have(text,"reach"+n);
  const expected="  have reach"+n+" : (Q "+n+").take "+d+"∈selectRows\n      (highCarry (b+"+n+") (Q "+n+") "+d+") pAt"+n+"_0 pAt"+n+"_1 := by\n    have moved := caps_two_step_tagged_tree_forward_mem\n      width rows hc b hb "+s+" (by decide) (by decide)\n      "+k+" (by decide) hw"+k+" pAt"+s+"_0 pAt"+s+"_1 pTree"+n+"_0 pTree"+n+"_1\n      (targetGuard "+(s+1)+") (targetGuard "+n+")\n      reach"+s+" guard"+(s+1)+" guard"+n+" step"+s+"\n    rw [members_selectTree] at moved\n    exact moved";
  ck("complete-transport:"+s,current===expected);ck("full-finite-signature:"+s,finite.get("step"+s)?.type==="theorem step"+s+" :\n    twoStepClaim "+s+" pAt"+s+"_0 pAt"+s+"_1 pTree"+n+"_0 pTree"+n+"_1 (targetGuard "+(s+1)+") (targetGuard "+n+")");blocks.push({kind:"actual_transport",phase:s,current,finite:finite.get("step"+s)});
 }
 ck("empty-both45",finite.get("pTree45_0")?.body===".empty"&&finite.get("pTree45_1")?.body===".empty");
 ck("exact-empty-contradiction",ds[1].body.endsWith("simpa only [selectRows,pAt45_0,pAt45_1,pTree45_0,pTree45_1,\n    members,ite_self,List.not_mem_nil] using reach45"));
 return{checks,blocks,declarations:ds};
}
