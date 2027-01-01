// Reproduce: node audit.js
const table="8 39 20\n1 0 1 0 1 0 1 0\n17 5 0 1 13 4 14 12 9 8 15 16 17 13 17 9 1 4 4 11 8 16 0 9 14 11 9 11 6 13 18 9 4 7 17 15 9 7 13\n8 13 5 1 5 8 9 8 2 18 14 13 15 12 12 7 11 5 8 6 10 15 7 10 4 7 2 2 8 10 13 8 14 11 15 14 5 17 11\n17 6 11 2 10 16 18 16 5 17 10 8 12 6 5 16 2 11 16 13 1 11 16 0 9 14 4 4 17 1 7 18 9 4 12 9 12 15 4\n8 14 8 4 3 8 16 16 12 13 9 9 11 9 11 12 9 4 9 11 5 3 9 7 10 4 9 8 12 9 8 16 8 14 7 3 3 9 10\n17 8 17 8 6 17 13 14 6 8 0 0 4 0 4 5 9 10 9 2 11 6 18 15 0 9 18 17 4 9 18 12 18 8 15 6 7 9 1\n8 16 16 16 14 14 12 9 11 14 8 0 4 4 4 9 15 0 0 12 4 8 15 15 6 10 8 17 12 14 8 12 12 17 14 12 13 16 10\n17 13 14 14 10 10 6 0 4 9 17 0 8 8 9 9 10 1 1 4 9 17 11 11 14 0 18 15 6 9 18 5 6 16 10 6 8 14 1\n8 12 9 10 6 2 7 6 4 14 7 8 8 16 18 9 0 2 2 5 14 7 10 4 7 5 9 15 12 16 8 14 11 13 8 7 14 13 6\n17 3 1 13 17 11 14 3 18 1 2 0 7 3 14 12 15 9 7 13\n12 11 4 5 12 10 7 8 12 10 3 2 7 10 8 8 9 5 17 11\n6 3 9 11 5 1 15 17 5 1 7 4 15 0 17 16 18 11 15 4\n10 9 13 1 7 6 7 14 13 6 8 11 10 6 8 15 16 11 8 10\n2 0 7 3 14 12 15 9 7 13 17 3 1 13 17 11 14 3 18 1\n3 2 7 10 8 8 9 5 17 11 12 11 4 5 12 10 7 8 12 10\n7 4 15 0 17 16 18 11 15 4 6 3 9 11 5 1 15 17 5 1\n8 11 10 6 8 15 16 11 8 10 10 9 13 1 7 6 7 14 13 6\n";
const report={"controls":1280,"sourceFrame":139,"targetFrame":159,"results":[{"centreLength":40,"evals":3003,"projectionTrials":429,"bestFrameMismatch":16,"bestFrameL1":100,"centreMismatchAtBest":19,"maxPrefix":141,"minTotalMismatch":33,"bestHalf":[8,9,7,11,8,11,5,9,2,9,9,8,14,13,14,5,17,11,1,7],"frameEdges":0,"returns":0},{"centreLength":60,"evals":3003,"projectionTrials":429,"bestFrameMismatch":14,"bestFrameL1":97,"centreMismatchAtBest":29,"maxPrefix":140,"minTotalMismatch":42,"bestHalf":[8,18,13,17,18,1,10,0,5,15,16,7,6,17,1,8,10,4,9,15,0,4,17,0,7,6,9,14,9,4],"frameEdges":0,"returns":0},{"centreLength":80,"evals":3003,"projectionTrials":429,"bestFrameMismatch":16,"bestFrameL1":96,"centreMismatchAtBest":36,"maxPrefix":140,"minTotalMismatch":50,"bestHalf":[17,14,9,17,10,16,6,3,1,3,8,6,18,9,9,4,6,6,2,6,18,3,14,7,15,9,9,17,1,12,14,11,15,10,14,2,12,8,18,6],"frameEdges":0,"returns":0},{"centreLength":120,"evals":3003,"projectionTrials":428,"bestFrameMismatch":16,"bestFrameL1":89,"centreMismatchAtBest":52,"maxPrefix":140,"minTotalMismatch":65,"bestHalf":[18,7,1,7,17,9,1,17,13,10,9,8,13,18,9,6,5,18,8,5,12,15,0,17,8,6,15,7,0,5,16,9,0,15,18,4,17,13,3,18,1,6,6,4,7,13,14,2,14,13,13,6,4,10,4,0,1,15,11,15],"frameEdges":0,"returns":0}],"frameEdges":0,"returns":0};
function audit(table, report){
 const a=table.trim().split(/\s+/).map(Number),[p,b,m]=a,G=a.slice(3,3+p);
 const B=Array.from({length:p},(_,i)=>a.slice(3+p+i*b,3+p+(i+1)*b)),W=Array.from({length:p},(_,i)=>a.slice(3+p+p*b+i*m,3+p+p*b+(i+1)*m));
 const rev=x=>x.slice().reverse(), frame=(t,q)=>B[t].concat(...Array.from({length:q},()=>W[t]));
 const template=(t,q,c)=>frame(t,q).concat(c,rev(frame(t,q)));
 function val(x){let z=0n;for(let i=x.length-1;i>=0;i--)z=10n*z+BigInt(x[i]);return z;}
 function step(x){let d=[],c=0;for(let v of x){v+=c;d.push(v%10);c=Math.floor(v/10);}if(c)d.push(c);while(d.length>1&&!d.at(-1))d.pop();return d.map((v,i)=>v+d[d.length-1-i]);}
 function eq(x,y){return x.length===y.length&&x.every((v,i)=>v===y[i]);}
 const out=[];
 for(const item of report.results){let h=item.bestHalf,c=h.concat(rev(h)),z=template(0,5,c),u=template(0,8,c),n=val(z),N=val(u),shield=0,lift=0,numeric=0,nonpal=0;
 for(let t=0;t<=80;t++){let ph=t%8,k=b+m;let D=z.slice(k,z.length-k);
 if(eq(z,template(ph,1,D))&&D.every(v=>v>=0&&v<=18)){shield++;if(eq(u,template(ph,4,D)))lift++;}
 if(val(z)!==n||val(u)!==N)throw Error("numeric mismatch");numeric+=2;
 for(let s of [n,N]){let x=s.toString();if(x!==[...x].reverse().join(""))nonpal++;else throw Error("palindrome");}
 if(t===80)break;
 z=step(z);u=step(u);n+=BigInt([...n.toString()].reverse().join(""));N+=BigInt([...N.toString()].reverse().join(""));
 }
 const frameErrors=frame(0,6).filter((v,i)=>z[i]!==v).length,wideErrors=frame(0,9).filter((v,i)=>u[i]!==v).length;
 if(frameErrors!==item.bestFrameMismatch||frameErrors!==wideErrors)throw Error("frame mismatch");
 out.push({centreLength:item.centreLength,shieldRows:shield,exactLiftRows:lift,numericChecks:numeric,nonpalChecks:nonpal,frameErrors,wideErrors});}
 return out;
}
console.log(JSON.stringify(audit(table,report),null,2));
