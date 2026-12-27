const checkSixth03Arithmetic = function(){
 const floor=x=>Math.floor(x/10), mod=x=>x%10;const stats={},fail=[];function test(f,tuple,ok){stats[f]=(stats[f]||0)+1;if(!ok)fail.push({family:f,tuple});}
 const rel=(y,c)=>c===0&&((y<=9&&![2,4,7].includes(y))||y===15)||c===1&&((y<=10&&![2,6,8].includes(y))||y===14);
 for(let y=0;y<=15;y++)for(let c=0;c<=1;c++)if(rel(y,c))test("selected_carries",{y,c},(y!==10||c===1)&&(y!==15||c===0)&&(y!==14||c===1));
 for(let m=0;m<=1;m++)test("thirteen_carry",{m},floor(13+m)===1);
 for(let v=0;v<=18;v++)for(let f=0;f<=1;f++)for(let t=0;t<=1;t++){const s=floor(v+f),Y1=mod(1+s)+mod(v),Y2=mod(10+s)+mod(v+1);if(s<=1&&floor(Y1+t)===1)test("ten_images",{v,f,s,Y:Y1,t},[8,9,17,18].includes(v));if(s<=1&&floor(Y2+t)===1)test("fifteen_images",{v,f,s,Y:Y2,t},[8,17,18].includes(v));}
 for(let q=0;q<=18;q++)for(let e=0;e<=1;e++)for(let f=0;f<=1;f++)for(let t=0;t<=1;t++){const v=mod(q+e)+mod(q+1),s=floor(v+f);if(v>18||s>1)continue;const Y1=mod(1+s)+mod(v),Y2=mod(10+s)+mod(v+1);
 if(floor(q+e)===1&&floor(Y1+t)===1)test("ten_sixth_fiber",{q,e,v,f,s,Y:Y1,t},((q===13&&e===1)||(q===14&&e===0)||q===18)&&(!(q===13||(q===18&&e===0))||t===1));
 if(floor(q+e)===0&&floor(Y2+t)===1)test("fifteen_sixth_fiber",{q,e,v,f,s,Y:Y2,t},((q===3&&e===1)||q===8)&&(!(q===3||(q===8&&e===0))||t===1));}
 for(let q=0;q<=18;q++)for(let e=0;e<=1;e++)for(let h=0;h<=1;h++)for(let f=0;f<=9;f++){const v=mod(q+e)+mod(q+h);if(floor(q+e)===1&&floor(v+f)===0)test("zero_prefix_sixth_fiber",{q,e,v,f,h},q>=9&&q<=14&&(q!==9||e===1)&&(!(h===1&&q===14)||e===0));}
 for(let f=0;f<=9;f++)for(let t=0;t<=1;t++){const v=9,Y=9+mod(v+1);if(floor(v+f)===0&&floor(Y+t)===1)test("zero_prefix_nine_image",{v,f,Y,t},f===0&&t===1);}
 for(const p of [1,9,10])for(let s=0;s<=1;s++){const a=4+floor(p+s)+mod(p+1);for(const [aa,l] of [[0,0],[2,0],[4,1],[6,1]])if(a===aa)test("upper_correlated_carry",{a,l,s,p},l===1&&(p!==9||s===0));}
 function upper(y,c,q,e,f,t){return (y!==10||(((q===13&&e===1)||(q===14&&e===0)||q===18)&&(!(q===13||(q===18&&e===0))||t===1)))&&(y!==15||(((q===3&&e===1)||q===8)&&(!(q===3||(q===8&&e===0))||t===1)))&&(y!==9||c!==1||(q>=9&&q<=14&&(q!==9||e===1)&&(!(q===9||(q===14&&e===1))||(f===0&&t===1))))&&(y!==14||(q>=9&&q<=14&&(q!==9||e===1)&&(q!==14||e===0)&&(q!==14||(f===0&&t===1))));}
 const branchCounts={};for(let q=0;q<=18;q++)for(let e=0;e<=1;e++)for(let y=0;y<=15;y++)for(let f=0;f<=1;f++)for(let t=0;t<=1;t++){const c=floor(q+e);if(!rel(y,c))continue;const m=floor(y+c),v=mod(q+e)+mod(q+floor(y)),p=mod(y+c)+mod(y),s=floor(v+f),Y=mod(p+s)+mod(v+floor(p+1)),l=floor(Y+t),a=3+m+floor(p+s)+mod(p+1);if(v>18||s>1)continue;if(m===1&&![[0,0],[2,0],[4,1],[6,1]].some(([aa,ll])=>a===aa&&l===ll))continue;
 test("profile_of_actual_edges",{q,y,e,c,v,p,f,s,Y,t,a,l,m},upper(y,c,q,e,f,t));if([10,15,14].includes(y)||(y===9&&c===1))branchCounts[y]=(branchCounts[y]||0)+1;}
 return {schema:"e8-sixth03-independent-bounded-arithmetic-check-v1",status:fail.length?"FAIL":"PASS",families:stats,selected_profile_branch_counts:branchCounts,total_satisfying_assignments:Object.values(stats).reduce((a,b)=>a+b,0),counterexamples:fail,coverage:"Every bounded Nat parameter in the stated arithmetic implications is enumerated; derived s,Y,v,p,m,a,l use their exact equations. In the unbounded f zero-prefix lemmas, hzero implies f<=9, covering the full antecedent. The profile oldRelation implies y<=15 and c is a bit. This is a semantic cross-check, not Lean compilation.",actions:{Lean_invocations:0,accepted_proof_replays:0,graph_searches:0}};
};
checkSixth03Arithmetic();
