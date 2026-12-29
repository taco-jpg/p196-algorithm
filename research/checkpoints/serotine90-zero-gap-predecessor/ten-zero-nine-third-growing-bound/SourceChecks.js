function OHighCheck479(input){
 const P=eval("("+input.source_parser+")")(),get=k=>input.bodies.find(x=>x.key===k).body;
 const s=get("OHigh179SelectedSource479"),old=get("OHigh179Source479"),audit=get("OHigh179Audit479"),donor=get("N1122High436Source479");
 const checks=[];let assignments=0;
 const check=(name,pass,detail)=>checks.push({name,pass,detail});
 let bad=[],hits=0;
 for(let x=0;x<=18;x++)for(let c=0;c<=1;c++){assignments++;if(10+10*c===x+1){hits++;if(!(x===9&&c===0))bad.push({x,c});}}
 check("scalar_ten_head",!bad.length,{hits,bad});bad=[];hits=0;
 for(let x=0;x<=18;x++)for(let c=0;c<=1;c++)for(let b=0;b<=1;b++){assignments++;if(10*c===x&&Math.floor((x+b)/10)===1){hits++;if(!(x===10&&c===1))bad.push({x,c,b});}}
 check("scalar_zero_second",!bad.length,{hits,bad});bad=[];hits=0;
 for(let x=0;x<=18;x++)for(let c=0;c<=1;c++)for(let b=0;b<=1;b++){assignments++;if(9+10*c===x&&Math.floor((x+b)/10)===1){hits++;if(!(x===9&&c===0&&b===1))bad.push({x,c,b});}}
 check("scalar_nine_second",!bad.length,{hits,bad});bad=[];hits=0;
 for(let b=0;b<=1;b++){assignments++;if(Math.floor((9+b)/10)===1){hits++;if(b!==1)bad.push({b});}}
 check("scalar_terminal_nine",!bad.length,{hits,bad});
 const names=["growing_ten_zero_nine_third_le_ten","numeric_ten_zero_nine_eleven_nongrowing"],ds=names.map(n=>P.declaration(s,n)),es=P.examples(audit);
 check("unchanged_public_types",names.every(n=>P.normalize(P.declaration(s,n).type)===P.normalize(P.declaration(old,n).type)),ds.map(d=>d.args));
 check("full_imported_types_and_calls",es.length===2&&ds.every((d,i)=>P.normalize(d.type)===P.normalize(es[i].type)&&P.normalize(es[i].proof)===("P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound."+names[i]+" "+d.args.join(" "))),ds.map(d=>d.args.length));
 const copies=["fringe_carry_equations","fringe_growing_equation","canonical_next_map","one_step_clock","bit_one"];
 check("five_literal_adapters",copies.every(n=>P.declaration(s,n).declaration===P.declaration(donor,n).declaration),copies);
 check("delimiter_and_forbidden_tokens",P.balanced(s)&&P.balanced(audit)&&!(/\b(sorry|admit|axiom)\b/.test(s)),null);
 return{schema:"p196-ten-zero-nine-third-checks479",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,pass:checks.filter(x=>x.pass).length,total:checks.length,new_scalar_assignments:assignments,native_execution:0,inverse_enumeration:0,rank_propagation:0};
}
