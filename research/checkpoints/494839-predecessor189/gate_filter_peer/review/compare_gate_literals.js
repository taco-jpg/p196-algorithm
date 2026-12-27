function compareGateLiteralArithmetic(input,H,U){
 const source=input.pending.text,finite=input.finite.text,packed=input.packed.text;
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function check(label,pass,details){checks.push({label,pass:!!pass,...(details===undefined?{}:{details})});}
 function norm(s){return s.replace(/\s+/g,"");}
 check("exact-two-gate-definition",norm(U.declBlock(packed,"gateTwo").body)==="decide((q.getD120+(q.getD130+eta)/10)/10=required)");
 check("exact-third-gate-definition",norm(U.declBlock(packed,"gateThree").body)==="decide((q.getD120+(q.getD130+(q.getD140+eta)/10)/10)/10=required)");
 function rows(name){const b=U.declBlock(source,name).body;check("tree-constructor-only:"+name,b.replace(/\[(?:\s*\d+\s*,)*\s*\d+\s*\]/g,"X").replace(/\.node|\.empty|X|[()\s]/g,"")==="");return[...b.matchAll(/\[(?:\s*\d+\s*,)*\s*\d+\s*\]/g)].map(m=>JSON.parse(m[0]));}
 const outputs={two:[],third:[]},records=[],counts={two:[],third:[]},before={two:[],third:[]};
 for(const kind of ["two","third"])for(let code=0;code<8;code++){
  const prefix=kind==="two"?"pendingTwo":"pendingThird",a=code===7?[]:rows(prefix+code),out=[];
  before[kind].push(a.length);
  for(let index=0;index<a.length;index++){
   const q=a[index],required=code%2;
   check("literal-domain:"+kind+"/"+code+"/"+index,q.length===(kind==="two"?14:15)&&q.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18));
   const inlets=[0,1].map(eta=>{
    const carry13=kind==="two"?Math.floor((q[13]+eta)/10):Math.floor((q[13]+Math.floor((q[14]+eta)/10))/10);
    const carry12=Math.floor((q[12]+carry13)/10);
    return{eta,carry13,carry12,compatible:carry12===required};
   });
   const retained=inlets.some(x=>x.compatible);if(retained)out.push(q);
   records.push({kind,code,index,row:q,inlets,retained});
  }
  outputs[kind].push(out);counts[kind].push(out.length);
 }
 const twoExpected=JSON.parse(U.declBlock(finite,"twoCounts").body.trim()),thirdExpected=JSON.parse(U.declBlock(finite,"thirdCounts").body.trim());
 check("all-eight-two-counts",eq(counts.two,twoExpected));check("all-eight-third-counts",eq(counts.third,thirdExpected));
 const twoOne=JSON.parse(U.declBlock(finite,"twoOneRows").body.trim()),thirdOne=JSON.parse(U.declBlock(finite,"thirdOneRow").body.trim());
 check("exact-code1-two-list-and-order",eq(outputs.two[1],twoOne));
 check("exact-code1-third-singleton",eq(outputs.third[1],[thirdOne]));
 const witness=records.find(r=>r.kind==="third"&&r.code===1&&eq(r.row,thirdOne));
 check("unique-third-zero-inlet-false",!!witness&&witness.inlets[0].compatible===false);
 check("unique-third-one-inlet-true",!!witness&&witness.inlets[1].compatible===true);
 const totalBefore=before.two.reduce((a,b)=>a+b,0)+before.third.reduce((a,b)=>a+b,0),totalAfter=counts.two.reduce((a,b)=>a+b,0)+counts.third.reduce((a,b)=>a+b,0);
 check("original-total",totalBefore===2722);check("retained-total",totalAfter===1944);check("removed-total",totalBefore-totalAfter===778);
 return{schema:"p196-gate-filter-independent-literal-arithmetic-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",input_pins:{pending:input.pending.pin,finite:input.finite.pin,packed:input.packed.pin},counts:{checks:checks.length,literal_rows:records.length,binary_inlet_checks:2*records.length,before,after:counts,total_before:totalBefore,total_after:totalAfter,removed:totalBefore-totalAfter},checks,records,outputs,unique_third_code1:witness,scope:{arithmetic:"Nested natural quotient predicates only",temporal_transitions:0,classifiers:0,models:0,Lean_or_native_calls:0,actual_cap_existence_claim:false}};
}