function reviewEarlier29(input){
 const {H,U,bareDecl}=new Function(input.utilities+"return{H,U,bareDecl};")(),checks=[],certificates=[];
 const check=(label,pass,detail)=>{checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(label);},ws=s=>s.replace(/\s+/g,"");
 const name="earlier_eleven_following_four_D_profiles",module="P196.Direct196Nongrowth.EarlierElevenFollowingFourD",pname="three_growing_following_four_D_profiles";
 const sig=U.signature(input.source,name),aud=U.signature(input.audit,"audit_"+name),parent=U.signature(input.parent,pname),body=U.decl(input.source,name);
 check("source frozen",H.textPin(input.source).git_blob==="ac5d9f45472490a0a6b1b197e1ab874bab7392ff");
 check("audit frozen",H.textPin(input.audit).git_blob==="7efc19c23c64adcb7b5ede16003296801428d18c");
 check("full15 parent frozen",H.textPin(input.parent).git_blob==="b840c3c9660d445e8727e1b9c9d664677d220847");
 check("donor frozen",H.textPin(input.donor).git_blob==="4d074a92bc0ef718e8a1d958c028fbea37d5e43c");
 const names=["m","k","j","c","b","f","a","e","d","N","i","hm","hk","hj","hc","hb","hf","ha","he","hRoom","hGrowth","hNG","hMaps","hMPrevious","hLow","hBackPhases","hDOptions","hPreviousBackA","hPrevious"];
 check("full29 ordered inputs",JSON.stringify(sig.names)===JSON.stringify(names));
 check("full29 applied audit type",ws(sig.source_type)===ws(aud.source_type));
 check("metadata full type",ws(sig.source_type)===ws(input.metadata.complete_type));
 const ret=sig.returnType.trim();let depth=0,end=-1;for(let i=0;i<ret.length;i++){if(ret[i]==="(")depth++;if(ret[i]===")")depth--;if(i>0&&depth===0){end=i;break;}}
 check("whole full15 return retained",end>0&&ws(ret.slice(1,end))===ws(parent.returnType.replace(/\bN\b/g,"(N+1)")));
 check("sole exact parent import",input.source.startsWith("import P196.Direct196Nongrowth.ThreeGrowingFollowingFourD\n")&&(input.source.match(/^import /gm)||[]).length===1);
 check("no placeholders or new axioms",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(input.source+"\n"+input.audit));
 for(const h of ["back_bit","nongrowing_balance","growing_balance","column_constraints"])check("literal donor "+h,bareDecl(input.source,h)===bareDecl(input.donor,h));
 const calls=[
 "column_constraints m N i hm hRoom.2","column_constraints m N (i-1) hm (by omega)",
 "column_constraints k (N+1) i hk (by omega)","column_constraints j (N+1) i hj (by omega)",
 "column_constraints c (N+1) i hc (by omega)","column_constraints b (N+1) i hb (by omega)",
 "growing_balance m N i hm hRoom.1 hRoom.2 hGrowth.1",
 "nongrowing_balance k (N+1) i hk (by omega) hNG.1",
 "nongrowing_balance j (N+1) i hj (by omega) hNG.2.1",
 "nongrowing_balance c (N+1) i hc (by omega) hNG.2.2.1",
 "nongrowing_balance b (N+1) i hb (by omega) hNG.2.2.2",
 "_root_.P196.Direct196Nongrowth.ThreeGrowingFollowingFourD."+pname+" f a e d (N+1) i hf ha he ⟨hRoom.1,by omega⟩ hGrowth.2 hMaps.2.2.2.2.2 hDOptions hPreviousBackA hPrevious"];
 for(const call of calls)check("exact supplier call "+call,ws(body).includes(ws(call)));
 check("full29 audit application",ws(input.audit).includes(ws("exact "+module+"."+name+" "+names.join(" "))));
 check("both axiom queries",[input.source,input.audit].every(s=>s.includes("#print axioms "+module+"."+name)));
 check("four retained back phases",["f(i-1)=5","f(i-1)=6","f(i-1)=14","f(i-1)=15"].every(s=>ws(sig.binderText).includes(s)));
 check("no stronger next room caller",!ws(sig.binderText).includes("i+1<N"));
 check("same current M previous eleven",ws(sig.binderText).includes("hMPrevious:m(i-1)=11∧carrymi=1"));
 check("three thirteen-way parent splits",(body.match(/^    rcases hRows with /gm)||[]).length===3);
 check("phase six parent-only Fzero",ws(body).includes(ws("have hFZero : f i=0 := by")));
 check("phase fifteen eliminated",(body.match(/rcases hFifteen with/g)||[]).length===1&&body.trim().endsWith("exfalso\n    omega"));
 const en=JSON.parse(input.preparation);check("preparation pinned",H.textPin(input.preparation).git_blob==="a02881eeb70a0895cb7f25cf54979d27c2360bb9");
 check("eleven retained rows",en.group_count===11&&input.rows.length===11&&input.metadata.groups.length===11);
 check("preparation groups unchanged",JSON.stringify(en.groups)===JSON.stringify(input.metadata.groups));
 for(const[k,g]of en.groups.entries()){
  check("row "+k+" full arithmetic tuple",g.tuple.length===24&&g.tuple.every(Number.isInteger));
  check("row "+k+" phase allowed",[5,6,14].includes(g.tuple[0]));
  check("row "+k+" M/K contraction",g.tuple[0]===14?g.tuple[1]===18&&g.tuple[2]===11:g.tuple[1]===9&&g.tuple[2]===1);
  for(const [j,expr]of[[0,"backCarrymN(i+1)="],[1,"backCarryf(N+1)(i+1)="]]){
   const values=[...new Set(g.free_ports.map(v=>v[j]))];
   check("row "+k+" free port "+j,values.length===1?ws(input.rows[k]).includes(expr+values[0]):!ws(input.rows[k]).includes(expr));
  }
 }
 function cert(label,rows){const sum={};for(const r of rows){if(r.kind!=="eq"&&r.weight<0)throw Error("Negative inequality weight");for(const[k,v]of Object.entries(r.vector))sum[k]=(sum[k]||0)+v*r.weight;}for(const k of Object.keys(sum))if(sum[k]===0)delete sum[k];check(label,Object.keys(sum).length===1&&sum.one<0,sum);certificates.push({label,rows,sum,scope:"Universal affine certificate under the literal helper bounds; not a Lean execution."});}
 const v=(kind,vector,weight=1)=>({kind,vector,weight});
 cert("K lower one",[
 v("eq",{K:1,Mn:10,M:-1,Mb:-1,one:-2}),
 v("ge",{M:1,one:1,Mn:-10}),v("ge",{Mb:1}),v("ge",{K:-1})]);
 cert("K upper eleven",[
 v("eq",{K:1,Mn:10,M:-1,Mb:-1,one:-2},-1),
 v("ge",{Mn:10,one:8,M:-1}),v("ge",{one:1,Mb:-1}),v("ge",{K:1,one:-12})]);
 check("K bound source tied to exact M equation",["rw [hMaps.1,hMPrevious.1,hMPrevious.2,hMPBack] at hMK","rw [hMPrevious.2] at hMC","have hKBounds : 1≤k i ∧ k i≤11 := by omega"].every(x=>ws(body).includes(ws(x))));
 return{schema:"p196-earlier-eleven29-author-source-review-v1",status:"PASS_SOURCE_AUTHOR_NATIVE_PENDING",checks,check_count:checks.length,certificates,manual_findings:input.manual,manual_count:input.manual.length,source:H.textPin(input.source),audit:H.textPin(input.audit),parent:H.textPin(input.parent),full_arity:29,supplier_operands:76,audit_arguments:29,preparation_replays:0,old_parent_program_replays:0,source_audit_corrections:0,native:null};
}