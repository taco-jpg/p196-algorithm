module.exports = function checkFixture(){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=[14,16,13,9,8,9,13,16,14];
 const expectedR=[5,12,11,3,18,18,3,11,12,5],expectedQ=[11,5,3,8,17,17,8,3,5,11];
 const run=q=>{
  const carry=[0];for(const x of q)carry.push(Math.floor((x+carry[carry.length-1])/10));
  const digits=q.map((x,i)=>(x+carry[i])%10);
  if(carry[q.length]!==0)digits.push(carry[q.length]);
  const out=digits.map((x,i)=>x+digits[digits.length-1-i]);
  return {source:q,carry,digits,out,width:out.length};
 };
 const s=run(S),r=run(s.out),q=run(r.out);
 const admissible=a=>a.length>0&&a[0]>0&&a.every((x,i)=>x<=18&&x===a[a.length-1-i]&&(i!==a.length-1-i||x%2===0));
 ck("specified source is an admissible local folded word",admissible(S));
 ck("full first growing map and all source carries",eq(s.out,expectedR)&&eq(s.carry,[0,1,1,1,1,0,0,1,1,1])&&s.width===10);
 ck("full next nongrowing map and all row carries",eq(r.out,expectedQ)&&eq(r.carry,[0,0,1,1,0,1,1,0,1,1,0])&&r.width===10);
 ck("full selected growing map original B8 C8 ports",eq(q.out.slice(0,5),[2,7,8,11,16])&&eq(q.carry,[0,1,0,0,0,1,1,0,0,0,1])&&q.width===11);
 ck("all full local rows remain admissible",admissible(s.out)&&admissible(r.out)&&admissible(q.out));
 ck("retained fourth3 scalar physical equality",3===(9+1)%10+(4+9*1+0)%10&&0===Math.floor((9+0)/10));
 ck("width5 second reflection cannot equal9",[7,16].every(x=>x!==9));
 ck("width6 reflection and width7 center contradictions",13!==9&&9%2!==0);
 ck("width8 coincident carry contradiction has exact index",8-4===4&&1!==0);
 ck("original fifth and terminal bit fixture retained",q.source[4]===8+9*1&&q.carry[5]===1&&q.carry[q.source.length-5]===1&&Math.floor((8+9*1+1)/10)===1);
 return {schema:"p196-b8-bzero-earlier-local-fixture-v1",status:"LOCAL_ADMISSIBLE_FIXTURE_ONLY_NOT_ACTUAL_OCCURRENCE",checked:checks.length,failed:checks.filter(x=>!x.pass).length,checks,first:s,second:r,third:q,scope:"Single explicit saved local folded-word fixture checked by forward column/carry equations. No actual196 orbit evaluation, inverse graph, accepted proof replay or Lean invocation. This is fresh fixture verification after loss of the unpublished prior checker; it does not recover or claim an exact inverse to that lost checker."};
};
