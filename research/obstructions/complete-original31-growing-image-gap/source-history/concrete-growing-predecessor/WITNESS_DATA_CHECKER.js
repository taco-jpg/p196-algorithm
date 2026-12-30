function witnessData291(source){
 const out=[],put=(id,actual,expected)=>out.push({id,actual,expected,status:actual===expected?"PASS":"FAIL"}),table=n=>{const re=new RegExp("def "+n+" \\(i : Nat\\) : Nat :=\\n  \\(\\[([0-9,]+)\\] : List Nat\\)\\.getD i 0");const m=re.exec(source);if(!m)throw Error("missing table "+n);return m[1].split(",").map(Number);};
 const names=["A","P","U","T","R","Q","B","C","D"],q=names.map(n=>table("Witness"+n)),width=[16,17,18,18,18,18,19,19,19];
 const carries=a=>{const c=[0];for(const x of a)c.push(Math.floor((x+c.at(-1))/10));return c;};
 for(let r=0;r<8;r++){const c=carries(q[r]),digits=q[r].map((x,i)=>(x+c[i])%10);if(c.at(-1))digits.push(c.at(-1));if(digits.length!==width[r+1])throw Error("width");for(let i=0;i<digits.length;i++)put(names[r]+"_to_"+names[r+1]+":"+i,digits[i]+digits[digits.length-1-i],q[r+1][i]);}
 const dsA=table("PredecessorDigits"),dsP=table("ImageDigits"),value=d=>d.reduceRight((n,x)=>10n*n+BigInt(x),0n);
 for(const [key,d,a,n] of [["predecessor",dsA,q[0],1599912029999998n],["image",dsP,q[1],10599911232199949n]]){put(key+":canonical_value",String(value(d)),String(n));for(let k=0;k<d.length;k++)put(key+":column:"+k,d[k]+d[d.length-1-k],a[k]);if(d.some(x=>x<0||x>9)||d.at(-1)===0)throw Error("canonical digit bounds");}
 const reverse=n=>BigInt([...String(n)].reverse().join(""));put("actual_step",String(value(dsA)+reverse(value(dsA))),String(value(dsP)));
 let n=value(dsP);for(let k=0;k<=6;k++){put("palindrome_at:"+k,n===reverse(n),k===6);if(k<6)n+=reverse(n);}
 return{schema:"P196_SOURCE291_CLOSED_WITNESS_DATA_V1",rows:out,passed:out.filter(x=>x.status==="PASS").length,failed:out.filter(x=>x.status==="FAIL"),last_palindrome:String(n),actual196_orbit_screen:false,native:false};
}
