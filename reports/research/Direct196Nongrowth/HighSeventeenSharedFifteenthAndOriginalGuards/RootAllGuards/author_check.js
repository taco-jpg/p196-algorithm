function reviewAllGuards(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();
 const checks=[],findings=[];const ck=(label,ok,detail)=>{if(!ok)throw Error(label);checks.push({label,pass:true,detail});};
 for(const[key,v]of Object.entries(input.files))U.exactPin(v.raw,v.pin,key);
 const {parentSource:ps,parentAudit:pa,source:ss,audit:aa}=input.files;
 const src=ss.raw,audit=aa.raw,ep="actual_high_seventeen_zero_all_guards";
 const addition="\n"+input.declaration+"\n#print axioms "+ep+"\n";
 ck("Complete parent source inverse",src.replace(addition,"")===ps.raw);
 ck("Complete parent audit prefix",audit.startsWith(pa.raw));
 const names=[...ps.raw.matchAll(/^theorem\s+(\S+)/gm)].map(m=>m[1]);
 ck("All12 previous public endpoints retained",names.length===12);
 for(const n of names){ck("Literal old public body "+n,U.decl(src,n)===U.decl(ps.raw,n));ck("Literal old full signature "+n,U.signature(src,n).header===U.signature(ps.raw,n).header);}
 ck("Whole private transport unchanged",U.decl(src,"actual_seven_step_guards")===U.decl(ps.raw,"actual_seven_step_guards"));
 const sig=U.signature(src,ep),base=U.signature(src,"actual_high_seventeen_zero_guard_profiles");
 ck("Exactly original7 caller",sig.names.join(" ")==="t W f ht hf hRoom hPrefix");
 ck("Original7 binders literal",sig.binderText.trim()===base.binderText.trim());
 const bp=base.returnType.slice(0,base.returnType.indexOf("iterPairs ff W 7="));
 ck("All same conclusion arrows and let-bound words retained",sig.returnType.startsWith(bp));
 ck("Arbitrary index only conclusion-side",sig.returnType.includes("∀ i, i<N+1 →")&&!sig.names.includes("i"));
 ck("Exact shared S guard",sig.returnType.includes("_root_.Direct196Nongrowth.DoubleLowGuard (s i)"));
 ck("Exact first row reflected carry",sig.returnType.includes("(carry s i+carry s (N+1-1-i))"));
 ck("Exact next row reflected carry",sig.returnType.includes("(carry v i+carry v (N+1-1-i))"));
 const con=base.returnType.slice(base.returnType.indexOf("iterPairs ff W 7="));
 const projects=[
  {path:[1],text:"iterPairs ff W 7=(N+1,s)"},
  {path:[2,2,1],text:"carry s (N+1)=0"},
  {path:[2,2,2,1],text:"carry v (N+1)=0"},
  {path:[2,2,2,2,1],text:"carry (nextColumns v (N+1)) (N+1)=0"}
 ];
 const norm=s=>s.replace(/\s+/g,"");
 for(const p of projects)ck("Actual retained clock projection "+p.path.join("."),norm(T.at(con,p.path))===norm(p.text),T.at(con,p.path));
 const dec=U.decl(src,ep);
 ck("Existing original7 supplier fully applied",dec.includes("t W f ht hf hRoom hPrefix hPal hF7 hF8"));
 ck("Private transport fully applied without reproof",dec.includes("actual_seven_step_guards t W f s ht hf hSameActual\n    hFrame.2.2.1 hFrame.2.2.2.1 hFrame.2.2.2.2.1 hPal"));
 ck("No copied transport argument",!dec.includes("iterPairs_representation")&&!dec.includes("carry_congr_upto"));
 ck("Exact width normalization",dec.includes("simpa only [N,Nat.add_assoc] using hFrame.1")&&dec.includes("simpa only [N,Nat.add_assoc] using hGuards"));
 ck("Complete new imported audit",audit.includes("exact P196.Direct196Nongrowth.HighSeventeenZeroActualGuard."+ep+" "+sig.names.join(" ")));
 ck("No added import",src.match(/^import .+$/gm).join("\n")===ps.raw.match(/^import .+$/gm).join("\n"));
 ck("Only one new public endpoint",[...src.matchAll(/^theorem\s+(\S+)/gm)].length===13);
 ck("No proof placeholder",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(dec));
 findings.push("Existing original7 private transport is exported, with no new caller premise.","All12 prior public statements, bodies and complete imported audits are literal.","The arbitrary-index guard remains conclusion-side under Pal/F7seventeen/F8zero.","All clocks and the iterPairs equality come from the existing SAME frame.","The exact S and next-S carry positions are preserved through N=W+3 normalization.","No arithmetic enumeration, transport reproof, old producer or native execution occurred.");
 return{schema:"p196-root370-all-guards-author-review",status:"PASS_AUTHOR_SOURCE_ONLY_UNCOMPILED",checks,findings,source:ss.pin,audit:aa.pin,public_signature:sig,actual_transport_signature:U.signature(src,"actual_seven_step_guards"),projection_contracts:projects,source_body:dec,native:0};
}
