function reviewNineFourteenOneTwo(input,U){
 const out=[];const check=(name,pass,detail=null)=>out.push({name,pass:!!pass,detail});
 const s=input.source,a=input.audit,stmt=input.statement,m=input.module,t=input.theorem;
 check("only intended public theorem",(s.match(/^theorem /gm)||[]).length===1&&s.includes("theorem "+t+"\n"));
 check("public and imported full types exact",s.includes("theorem "+t+"\n"+stmt+" := by")&&a.includes("example\n"+stmt+" :="));
 check("exact unspecialized ten-argument application",a.includes(m+"."+t+" k W d hk hc hW h0 h1 h2 h3"));
 check("sole Foundation source import",(s.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums");
 check("source command inside namespace",s.indexOf("#print axioms "+m+"."+t)<s.lastIndexOf("end "+m));
 check("no sorry admit custom axioms or native_decide",!/(^|\s)(sorry|admit|native_decide)(\s|$)|^axiom\s/m.test(s+"\n"+a));
 for(const h of input.reused)check("byte-exact reused declaration "+h.name,s.includes(h.body),{origin:h.origin,bytes:U.utf8encode(h.body).length,sha256:U.sha256(U.utf8encode(h.body))});
 const ng=(x,lo,hi,y,p,q)=>p===Math.floor((x+lo)/10)&&hi===Math.floor((x+q)/10)&&y+10*(p+hi)===2*x+lo+q;
 for(const [lo,hi,y,w,p,q] of input.cells){let admissible=0,bad=[];for(let x=0;x<=18;x++)for(let aa=0;aa<=1;aa++)for(let bb=0;bb<=1;bb++){if(ng(x,lo,hi,y,aa,bb)){admissible++;if(x!==w||aa!==p||bb!==q)bad.push([x,aa,bb]);}}check("new scalar NG "+[lo,hi,y].join(","),admissible>0&&bad.length===0,{admissible,bad});}
 let badHead=[],headCases=0;for(let y=1;y<=9;y++)for(let x=0;x<=18;x++)for(let aa=0;aa<=1;aa++)for(let bb=0;bb<=1;bb++){if(y+10*aa===x+1&&Math.floor((x+bb)/10)===1){headCases++;if(x!==y+9||aa!==1)badHead.push([x,aa,bb,y]);}}check("small growing head",headCases>0&&!badHead.length,{cases:headCases,bad:badHead});
 for(const [name,head,y,r] of [["second8",11,8,6],["second4",10,4,3]]){let n=0,bad=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){if(b===Math.floor((x+c)/10)&&((x+1)%10+(head+b)%10)===y){n++;if(x!==r+9*b)bad.push([x,b,c]);}}check(name,n>0&&!bad.length,{cases:n,bad});}
 for(const [name,r,y,z] of [["third10",6,10,4],["third5",3,5,2]]){let n=0,bad=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let d=0;d<=1;d++){if(c===Math.floor((x+d)/10)&&((x+b)%10+(r+9*b+c)%10)===y){n++;if(x!==z+9*c)bad.push([x,b,c,d]);}}check(name,n>0&&!bad.length,{cases:n,bad});}
 let affineBad=[],zeroBad=[],smallBad=[];for(let r=1;r<=8;r++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){if(Math.floor((r+9*b+c)/10)!==b)affineBad.push([r,b,c]);for(let x=0;x<10;x++){if(r>=2&&(x+b)%10+(r+9*b+c)%10===0)zeroBad.push([x,r,b,c]);if(r===5&&(x+b)%10+(5+9*b+c)%10<=2)smallBad.push([x,b,c]);}}
 check("affine low carry bounded coefficients",!affineBad.length,affineBad);
 check("no zero delayed emission for coefficients2through8",!zeroBad.length,zeroBad);
 check("no returned small emission",!smallBad.length,smallBad);
 check("same canonical actual196 seed",stmt.includes("Canonical (orbit 196 k) d W"));
 check("time and width guards retained",stmt.includes("(hk : 4 ≤ k)")&&stmt.includes("(hW : 5 ≤ W)"));
 check("three nongrowing canonical pulls",input.publicProof.split("actual_step_back ").length-1===3);
 check("fourth actual predecessor exists",input.publicProof.includes("actual_predecessor (k-1-1-1) W c (by omega) hc3 hW"));
 check("original clock not reset",!input.publicProof.includes("orbit 196 0"));
 return {schema:"p196-source-author-review-v1",status:out.some(x=>!x.pass)?"FAIL":"SOURCE_CHECKS_PASS_NATIVE_PENDING",checks:out,checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,native_compilation:false,official_replay:false,imported_audit:false,scalar_enumeration_role:"Finite local sanity checks only; not a proof or an orbit occurrence census.",original196_status:"UNDECIDED"};
}
