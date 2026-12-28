function scalarEvidence(){
 const records=[];const test=(name,rows,condition)=>records.push({name,premise_count:rows.length,rows,failures:rows.filter(r=>!condition(r))});
 const ng=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 function rowsNG(lo,hi,y){const out=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(ng(x,lo,hi,y,a,b))out.push([x,a,b]);return out;}
 const fixed=[
 ["B.third",0,1,9,[14,1,1]],["B.fourth.j0",1,1,16,[17,1,1]],["B.fourth.j1",1,1,17,[18,1,0]],
 ["C.first",0,0,5,[2,0,1]],["C.second",0,1,2,[11,1,0]],["C.third",1,0,14,[6,0,1]],["C.fourth.j0",0,1,17,[18,1,1]],["C.fourth.j1",0,1,18,null],
 ["D.first",0,0,2,[1,0,0]],["D.second",0,0,11,[5,0,1]],["D.third",0,1,6,[13,1,0]],["D.fourth",1,0,18,[8,0,1]],
 ["F.first",0,0,10,[5,0,0]],["F.second.a0",0,0,4,[2,0,0]],["F.second.a1",0,0,13,[6,0,1]],["F.third.a0",0,0,18,[9,0,0]],["F.third.a1",0,1,18,null],["F.fourth",0,0,9,[4,0,1]],
 ["G.third",1,0,9,[4,0,0]],["G.fourth",0,0,4,[2,0,0]],
 ["H.third",0,1,4,[12,1,0]],["H.fourth",1,0,2,[0,0,1]]
 ];
 for(const [name,lo,hi,y,want]of fixed){const rs=rowsNG(lo,hi,y);test(name,rs,r=>want!==null&&JSON.stringify(r)===JSON.stringify(want));records[records.length-1].expected_count=want?1:0;records[records.length-1].count_ok=rs.length===(want?1:0);}
 let rows=[];
 for(let x=0;x<=18;x++)for(let j=0;j<=1;j++)for(let t=0;t<=1;t++)if(1===Math.floor((x+t)/10)&&6+j===x%10)rows.push([x,j,t]);
 test("A.fourth",rows,([x,j])=>x===16+j);
 rows=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)if(1===Math.floor((x+b)/10)&&5===x%10)rows.push([x,b]);
 test("B.G.second",rows,([x])=>x===15);
 rows=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)if(b===Math.floor((x+c)/10)&&9===(x+1)%10+(15+b)%10)rows.push([x,b,c]);
 test("B.G.third",rows,([x,b])=>x===3+9*b);
 rows=[];for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let r=0;r<=9;r++)rows.push([b,c,r,r+(3+9*b+c)%10]);
 test("B.G.fourth.upper",rows,r=>r[3]<=13);
 rows=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(a===Math.floor((x+b)/10)&&11===(x+1)%10+(11+a)%10)rows.push([x,a,b]);
 test("D.H.G.second",rows,([x,a])=>x===18&&a===1);
 rows=[];for(let a=0;a<=1;a++)for(let r=0;r<=9;r++)rows.push([a,r,r+(14+a)%10]);
 test("C.G.second.lower",rows,r=>r[2]>=4);
 rows=[];for(let b=0;b<=1;b++)for(let r=0;r<=9;r++)rows.push([b,r,r+(18+b)%10]);
 test("D.H.G.third.lower",rows,r=>r[2]>=8);
 rows=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)if(b===Math.floor((x+c)/10)&&13===(x+a)%10+(4+9*a+b)%10)rows.push([x,a,b,c]);
 test("E.third",rows,([x,a,b,c])=>x===9+9*b&&a<=b&&c<=b);
 rows=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let t=0;t<=1;t++)if(c<=b&&c===Math.floor((x+t)/10)&&8===(x+b)%10+(9+9*b+c)%10)rows.push([x,b,c,t]);
 test("E.fourth.correlated",rows,([x,b,c,t])=>x===9&&b===1&&c===0&&t===0);
 rows=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(1===Math.floor((x+b)/10)&&4+9*a===x%10)rows.push([x,a,b]);
 test("F.G.second",rows,([x,a])=>x===14&&a===0);
 rows=[];for(let b=0;b<=1;b++)for(let r=0;r<=9;r++)rows.push([b,r,r+(14+b)%10]);
 test("F.G.third.upper",rows,r=>r[2]<=14);
 rows=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)if(b===Math.floor((x+c)/10)&&12===(x+a)%10+(4+9*a+b)%10)rows.push([x,a,b,c]);
 test("I.G.third",rows,([x,a,b])=>x===8+9*b&&Math.floor((x+a)/10)===b);
 rows=[];for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let r=0;r<=9;r++)rows.push([b,c,r,r+(8+9*b+c)%10]);
 test("I.G.fourth.lower",rows,r=>r[3]>=7);
 return{scope:"Bounded scalar and cell-premise checks only, not graph expansion or Lean execution.",groups:records.length,failed_groups:records.filter(r=>r.failures.length||r.count_ok===false).length,records};
}