function verifyMarginThreeScalar(I){
 const checks=[],rows=[],ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
 const odd=[10,7,12,13,11,5,7,4],li=0,trace=[li];for(const a of odd)trace.push(Math.floor((a+trace.at(-1))/10));
 ck("phase7:fixed-left-low-scan",trace.at(-1)===0,{odd_word:odd,initial:li,trace,phase:7,shift:Math.floor(70/76)%8});
 const ranges=[];
 for(let y=1;y<=9;y++)for(let q=0;q<=9;q++){const head=(y+1)%10+(y+q)%10,eligible=y+q<=9&&(head<=7||10<=head&&head<=16),r={y,q,head,eligible};ranges.push(r);if(eligible){ck("clamp:"+y+","+q,y<=8&&Math.floor((y+1)/10)===0&&head===2*y+1+q,r);}}
 ck("clamp:nine-rejected",(9+1)%10+(9+0)%10===9&&!(9<=7||10<=9&&9<=16));
 const end=[];
 for(let l=0;l<=1;l++)for(let h=0;h<=1;h++){const out=(9+l)%10+(9+h)%10;end.push({l,h,out});ck("end-fiber:"+l+","+h,(out===18)===(l===0&&h===0),{l,h,out});}
 let admissible=0;
 for(let x=0;x<=18;x++)for(let m=0;m<=18;m++){
  const L10=0,H12=0,L11=Math.floor((x+L10)/10),L12=Math.floor((m+L11)/10),H11=Math.floor((m+H12)/10),H10=Math.floor((x+H11)/10);
  if(L12!==0)continue;admissible++;const second=(x+L10)%10+(x+H11)%10,third=(m+L11)%10+(m+H12)%10,r={x,m,L10,L11,L12,H10,H11,H12,second,third};
  rows.push(r);ck("actual-scan-chain:"+x+","+m,H11===0&&L11===H10&&m+H10<=9&&H10<=1&&second===2*(x%10)&&third===2*m+H10,r);
  for(let y=1;y<=8;y++){const first=2*y+1+H10;ck("parity:"+y+","+x+","+m,second%2===0&&(first+third)%2===1,{y,x,m,q:H10,first,second,third});}
 }
 ck("full-correlated-fibers",admissible===181,{admissible});
 for(const [width,js]of [[2,[8,9]],[5,[8,9,10,11,12]]])for(const j of js)ck("margin:"+width+","+j,j<8+width&&j+1<=8+width,{width,j,length:8+width,successor:j+1});
 ck("minimal-terminal-scans",9+1===8+2&&12+1===8+5);
 return{schema:"p196.margin-three-seam-ports-independent-scalar-checks.v1",scope:"Bounded arithmetic 和 literal phase-seven prefix only; no graph census or Lean execution.",checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,fail_count:checks.filter(x=>!x.pass).length,first_cap_fibers:ranges,terminal_nine_fibers:end,correlated_fibers:rows,phase_seven_low_trace:trace};
}
