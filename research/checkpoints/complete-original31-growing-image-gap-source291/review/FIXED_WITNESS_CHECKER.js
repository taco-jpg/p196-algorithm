function fixedWitness291(source){
 const rows=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,a,b=true)=>rows.push({name,status:eq(a,b)?"PASS":"FAIL",actual:a,expected:b});
 const digits=n=>Array.from(n.toString()).reverse().map(Number);
 const reverse=n=>BigInt(Array.from(n.toString()).reverse().join(""));
 const step=n=>n+reverse(n);
 const columns=d=>d.map((x,i)=>x+d[d.length-1-i]);
 const carry=q=>{const c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return c;};
 const next=q=>{const c=carry(q),d=q.map((x,i)=>(x+c[i])%10);if(c[q.length])d.push(c[q.length]);return columns(d);};
 const admissible=q=>q.length>0&&q[0]>0&&q.every((x,i)=>x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));
 const table=n=>{const re=new RegExp("def "+n+" \\(i : Nat\\) : Nat :=\\s*\\(\\[([^\\]]+)\\]");const m=re.exec(source);if(!m)throw Error("missing table "+n);return m[1].split(",").map(Number);};
 const predecessor=1599912029999998n,image=10599911232199949n;
 const labels=["A","P","U","T","R","Q","B","C","D"],widths=[16,17,18,18,18,18,19,19,19];
 let n=predecessor;const states=[],q=[],c=[];
 for(let i=0;i<labels.length;i++){states.push(n.toString());q.push(columns(digits(n)));c.push(carry(q[i]));check("physical_width:"+labels[i],digits(n).length,widths[i]);check("physical_columns:"+labels[i],q[i],table("Witness"+labels[i]));check("whole_admissible:"+labels[i],admissible(q[i]));if(i)check("independent_row_transition:"+labels[i-1]+"_"+labels[i],next(q[i-1]),q[i]);n=step(n);}
 const [A,P,U,T,R,Q,B,C,D]=q,[a,p,u,t,r,qq,b,cc]=c;
 check("canonical_predecessor_digits",digits(predecessor),table("PredecessorDigits"));
 check("canonical_image_digits",digits(image),table("ImageDigits"));
 check("exact_growing_image",states[1],image.toString());
 check("raw31_source_identity",source.includes("Original31Data WitnessA WitnessP WitnessU 16 17 18 11"));
 const phase=()=>A[11]===9+9*a[16-11]&&a[12]===a[16-11];
 const guards=[
 ["hA",admissible(A)],["hP",admissible(P)],["hU",admissible(U)],["hT",admissible(T)],["hR",admissible(R)],["hQ",admissible(Q)],["hB",admissible(B)],
 ["hWV",17===16+1],["hLW",18===17+1],["hGrowA",a[16]===1],["hGrowP",p[17]===1],
 ["hAP",eq(next(A),P)],["hPU",eq(next(P),U)],["hP0",P[0]===10],["hcU",u[18]===0],["hcT",t[18]===0],["hcR",r[18]===0],["hcQ",qq[18]===1],["hcB",b[19]===0],["hcC",cc[19]===0],
 ["hsmall",D.every(x=>x<=9)],["hPhase",phase()],
 ["hBoundary",12<17&&[1,10,8,17].includes(P[11])&&p[12]===Math.floor(P[11]/10)&&p[6]===Math.floor(P[11]/10)&&u[12]===0&&t[12]===1&&r[12]===1&&u[6]===1&&t[6]===0&&r[6]===0],
 ["hFuture",Q[11]===9&&qq[11]===1&&b[12]===0&&cc[12]===0]
 ];
 for(const [name,v]of guards)check("complete_original31_fixed_guard:"+name,v);
 n=image;const orbit=[];for(let k=0;k<=6;k++){orbit.push(n.toString());check("fixed_image_palindrome_time:"+k,n===reverse(n),k===6);n=step(n);}
 check("exact_first_palindrome",orbit[6],"1761661000001661671");
 check("same_A_selected_matched9",phase());
 check("image_P1",P[1],4);check("image_P2",P[2],14);
 check("growth_schedule",c.slice(0,8).map((x,i)=>x[q[i].length]),[1,1,0,0,0,1,0,0]);
 check("membership_width_bound_arithmetic",4*17-11+6,63);
 return {schema:"P196_SOURCE291_INDEPENDENT_FIXED_WITNESS_V1",checks:rows,count:rows.length,failed:rows.filter(x=>x.status!=="PASS").length,whole_states:states,paired_sum_rows:q,carry_rows:c,image_orbit_through6:orbit,guard_count:guards.length,source_screen_reexecuted:false,new_actual196_screen:false,scope:"One exact frozen witness only; BigInt integer reversal independently joined to carry-column equations.",temporal_note:{image_B_time:5,B_is_all_small:B.every(x=>x<=9),image_D_time:7,D_is_all_small:D.every(x=>x<=9),first_image_palindrome:6,minimal_D_first_hit_not_claimed:true}};
}