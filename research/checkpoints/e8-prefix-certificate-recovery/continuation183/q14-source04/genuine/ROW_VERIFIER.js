(function verifyRows(packet,source){
 const checks=[],check=(name,pass,details={})=>{checks.push({name,pass:!!pass,...details});if(!pass)throw Error(name);};
 function engine(){
  const env=new Map(),bounds=new Map();const C=n=>({c:n,t:{}});
  const key=e=>JSON.stringify([e.c,Object.entries(e.t).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b))]);
  function add(a,b){const t={...a.t};for(const[k,v]of Object.entries(b.t))t[k]=(t[k]||0)+v;for(const k of Object.keys(t))if(t[k]===0)delete t[k];return{c:a.c+b.c,t};}
  function scale(a,n){return{c:a.c*n,t:Object.fromEntries(Object.entries(a.t).map(([k,v])=>[k,v*n]).filter(([,v])=>v!==0))};}
  function interval(a){let lo=a.c,hi=a.c;for(const[k,v]of Object.entries(a.t)){const b=bounds.get(k);if(!b)throw Error("bound "+k);lo+=v>=0?v*b[0]:v*b[1];hi+=v>=0?v*b[1]:v*b[0];}return[lo,hi];}
  function atom(n){if(env.has(n))return env.get(n);if(!/^[ALH]_\d+_\d+$/.test(n))throw Error("unknown atom "+n);bounds.set(n,[0,n[0]==="A"?18:1]);return{c:0,t:{[n]:1}};}
  function quotient(a,b,mod){if(Object.keys(b.t).length||b.c<=0)throw Error("positive literal denominator");const d=b.c,[lo,hi]=interval(a);if(lo<0)throw Error("negative Nat range");const q0=Math.floor(lo/d),q1=Math.floor(hi/d);if(q0===q1)return mod?add(a,C(-q0*d)):C(q0);const k=(mod?"mod":"div")+":"+d+":"+key(a);bounds.set(k,mod?[0,d-1]:[q0,q1]);return{c:0,t:{[k]:1}};}
  function parse(s){s=s.replace(/\b([ALH])\s+(\d+)\s+(\d+)/g,"$1_$2_$3");const ts=s.match(/[ALH]_\d+_\d+|\d+|[()+*\/%-]/g)||[];if(ts.join("")!==s.replace(/\s/g,""))throw Error("unparsed expression "+s);let i=0;function primary(){const t=ts[i++];if(t==="("){const e=expr(0);if(ts[i++]!==")")throw Error("closing paren");return e;}if(/^\d+$/.test(t))return C(Number(t));return atom(t);}const prec={"+":1,"-":1,"*":2,"/":2,"%":2};function expr(min){let a=primary();while(i<ts.length&&prec[ts[i]]>=min){const op=ts[i++],b=expr(prec[op]+1);if(op==="+")a=add(a,b);else if(op==="-"){const z=add(a,scale(b,-1));if(interval(z)[0]<0)throw Error("unproved Nat subtraction");a=z;}else if(op==="*"){if(Object.keys(a.t).length===0)a=scale(b,a.c);else if(Object.keys(b.t).length===0)a=scale(a,b.c);else throw Error("nonlinear multiplication");}else a=quotient(a,b,op==="%");}return a;}const a=expr(0);if(i!==ts.length)throw Error("remaining expression");return a;}
  return{env,parse,key,interval,set:(k,v)=>env.set(k,typeof v==="number"?C(v):v)};
 }
 const initial={
 early:{A_9_1:14,A_9_2:10,A_9_3:6,A_9_4:10,A_9_5:10,A_9_6:6,L_9_1:0,H_9_7:0,H_10_7:1},
 zero:{A_11_0:11,A_11_1:6,A_11_2:6,A_11_3:2,A_11_4:5,L_11_0:0,H_11_5:0,H_12_5:1,H_13_5:0,H_14_5:0,H_15_5:0,H_16_5:1},
 last:{A_17_2:1,A_17_3:5,A_17_4:5,H_17_5:0,H_18_5:0,H_19_5:0,H_20_5:1}
 };
 const names={early:["a91","a92","a93","a94","a95","a96","he","h97","h107"],zero:["a110","a111","a112","a113","a114","hinlet","h11","h12","h13","h14","h15","h16"],last:["a172","a173","a174","h17","h18","h19","h20"],eleven:["a101","a102","a103","a104","a105","a106","hi101","hi102","hi103","hi104","hi105","hi106","hi91","hf"]};
 const odd={11:"Or.inl rfl",13:"Or.inr (Or.inl rfl)",17:"Or.inr (Or.inr (Or.inl rfl))",19:"Or.inr (Or.inr (Or.inr rfl))"},even={12:"Or.inl rfl",14:"Or.inr (Or.inl rfl)",16:"Or.inr (Or.inr (Or.inl rfl))",18:"Or.inr (Or.inr (Or.inr (Or.inl rfl)))",20:"Or.inr (Or.inr (Or.inr (Or.inr rfl)))"};
 const helpers=new Set(["bit_carry_two","bit_carry_six","bit_output_thirteen","bit_carry_twelve","bit_output_fourteen","bit_crop_fifteen","bit_carry_one","bit_output_seventeen","bits_carry_two","bit_output_eighteen","bits_carry_three","bits_output_nineteen","bits_twenty_one_exit_impossible","bit_carry_ten"]);
 const outputs={};let earlyEnv;
 for(const group of ["early","eleven","zero","last"]){
  const E=engine(),known=new Set(names[group]);if(group==="eleven"){for(const[k,v]of earlyEnv)E.set(k,v);E.set("L_10_1",1);}else for(const[k,v]of Object.entries(initial[group]))E.set(k,v);
  const full=packet.pieces[group];check("piece actually in full source "+group,source.includes(full));const results=[];
  for(const row of packet.row_tables[group]){
   const[k,u,i,rhs,rw]=row,target=k==="H"?"H":k==="L"?"L":"A",v=k==="O"||k==="E"?u+1:k==="C"?16:u,label=(target==="H"?"hi":target==="L"?"lo":"a")+v+i,limit=group==="early"||group==="eleven"?6:4;
   let expression,proof;if(k==="H"){expression="(A "+u+" "+i+"+H "+u+" "+(i+1)+")/10";proof="tr.high "+u+" "+i+" (by decide)";}
   else if(k==="L"){expression="(A "+u+" "+(i-1)+"+L "+u+" "+(i-1)+")/10";proof="tr.low "+u+" "+(i-1)+" (by decide)";}
   else if(k==="O"){expression="(A "+u+" "+i+"+L "+u+" "+i+")%10+(A "+u+" "+i+"+H "+u+" "+(i+1)+")%10";proof=u===9?"tr.odd9 "+i+" (by decide)":"tr.odd "+u+" ("+odd[u]+") "+i+" (by decide)";}
   else if(k==="E"){expression="(A "+u+" "+i+"+L "+u+" "+i+")%10+(A "+u+" "+(i-1)+"+H "+u+" "+i+")%10";proof=u===10?"tr.even10 "+i+" (by decide) (by decide)":"tr.even "+u+" ("+even[u]+") "+i+" (by decide) (by decide)";}
   else if(k==="C"){expression="(A 15 "+(i+1)+"+L 15 "+(i+1)+")%10+(A 15 "+(i+1)+"+H 15 "+(i+2)+")%10";proof="tr.crop15 "+i+" (by decide)";}
   else if(k==="R"){expression="10+L 15 5";proof="tr.raw16";}
   else throw Error("row kind");
   check("valid recurrence domain "+group+"/"+label,k==="L"?i>=1&&i-1<=limit:k==="E"?i>=1&&i<=limit:k==="C"?u===15&&i<=3:k==="R"?u===16&&i===4:i<=limit);
   const exact="  have "+label+" : "+target+" "+v+" "+i+"="+rhs+" := by\n    simpa only ["+rw.join(",")+"] using "+proof+"\n";
   check("exact simpa-only statement/call "+group+"/"+label,full.includes(exact));
   for(const r of rw){const name=r.split(/[ (]/)[0];check("available rewriting fact "+group+"/"+label+"/"+name,known.has(name)||helpers.has(name)||name==="Nat.add_zero"||name==="Nat.zero_add");}
   const expected=E.parse(expression),actual=E.parse(rhs);
   check("independent symbolic Nat reduction "+group+"/"+label,E.key(expected)===E.key(actual),{actual_expression:expression,claimed_rhs:rhs,normal_form:E.key(actual),range:E.interval(actual)});
   E.set(target+"_"+v+"_"+i,actual);known.add(label);results.push({label,normal_form:E.key(actual),range:E.interval(actual)});
  }
  outputs[group]=results;if(group==="early")earlyEnv=E.env;
 }
 const arithmetic=[];const ac=(name,pass)=>{arithmetic.push({name,pass:!!pass});if(!pass)throw Error("scalar "+name);};
 for(let e=0;e<=1;e++){
  ac("carry_two/"+e,Math.floor((2+e)/10)===0);ac("carry_six/"+e,Math.floor((6+e)/10)===0);ac("output13/"+e,(6+e)%10+6===12+e);ac("output14/"+e,5+(12+e+1)%10===8+e);ac("carry_one/"+e,Math.floor((1+e)/10)===0);ac("output17/"+e,(1+e)%10+1===2+e);ac("output18/"+e,(2+e+1)%10===3+e);ac("carry_ten/"+e,Math.floor((10+e)/10)===1);
  for(let f=0;f<=1;f++){
   ac("carry12/"+e+f,Math.floor((12+e+f)/10)===1);const b=(10+Math.floor((8+e+f)/10))%10;ac("crop15/"+e+f,b===0||(b===1&&(8+e+f)%10+(8+e+1)%10===0));ac("carry2bits/"+e+f,Math.floor((2+e+f)/10)===0);ac("carry3bits/"+e+f,Math.floor((3+e+f)/10)===0);ac("output19/"+e+f,(3+e+f)%10+(3+e)%10===6+2*e+f);
   for(let g=0;g<=1;g++)ac("exit21 lower bound/"+e+f+g,(4+g)%10+(6+2*e+f)%10>=10);
  }
 }
 check("44 tiny arithmetic checks",arithmetic.length===44&&JSON.stringify(arithmetic)===JSON.stringify(packet.arithmetic.checks));
 return{schema:"p196.e8-fourteen-memory-source04.independent-simpa-reduction-checks.v1",status:"PASS_SYMBOLIC_SOURCE_REDUCTIONS_NOT_LEAN_EXECUTION",check_count:checks.length,failed:0,checks,row_equations:106,groups:outputs,arithmetic_checks:arithmetic,arithmetic_count:44,no_old_census_replayed:true,source_compiled:false,qualification:"Symbolic normalization checks the stated natural-number carry equations under the existing trace bounds, not Lean elaboration. Exact call and rewrite-fact text is bound separately. The eight exit21 cases use arbitrary nonnegative z; no upper bound on z is added."};
})