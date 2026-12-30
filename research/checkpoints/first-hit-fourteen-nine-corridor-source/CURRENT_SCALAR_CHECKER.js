function corridorScalarCases(){
 const entry=[],step=[],exit=[],pair=[];
 const transitions=[[4,0,0,0,1],[9,0,1,0,1],[14,0,1,1,1],[14,1,1,1,0],[9,1,0,1,0],[4,1,0,0,0]];
 for(let a=0;a<2;a++)for(let r=0;r<2;r++){
  const applicable=9===14%10+(14+a)%10 && 9%10+(9+r)%10<=9;
  entry.push({a,r,applicable,pass:!applicable||(a===1&&r===1)});
 }
 for(let q=0;q<=18;q++)for(let x=0;x<2;x++)for(let z=0;z<2;z++){
  const v=(q+x)%10+(q+z)%10,y=Math.floor((q+z)/10),lowNext=Math.floor((q+x)/10);
  const applicable=v===9,record=[q,x,y,lowNext,z];
  step.push({q,x,z,v,record,applicable,pass:!applicable||transitions.some(t=>t.every((n,i)=>n===record[i]))});
 }
 for(let q=0;q<=18;q++)for(let x=0;x<2;x++)for(let z=0;z<2;z++)for(let r=0;r<2;r++){
  const v=(q+x)%10+(q+z)%10,d=v%10+(v+r)%10,lo=Math.floor((q+x)/10),hi=Math.floor((q+z)/10);
  const applicable=v>=10&&d<=9;
  const supported=v<=14&&((q>=4&&q<=7&&lo===0&&hi===0)||(q>=14&&q<=17&&lo===1&&hi===1))&&d===2*(v-10)+r;
  exit.push({q,x,z,r,v,d,lo,hi,applicable,pass:!applicable||supported});
 }
 for(let i=0;i<transitions.length;i++)for(let j=0;j<transitions.length;j++){
  const a=transitions[i],b=transitions[j],applicable=a[3]===b[1]&&a[4]===b[2];
  const p=!(a[0]===14&&a[1]===0)||b[0]===14;
  const q=!(a[0]===4&&a[1]===1)||b[0]===4;
  pair.push({i,j,current:a,following:b,applicable,pass:!applicable||(p&&q)});
 }
 return {schema:"p196-fourteen-nine-corridor-current-nat-cells-v1",status:"NECESSARY_SCALAR_IMPLICATIONS_ONLY_NOT_TRAJECTORIES",entry,step,exit,pair,transitions,
   summaries:Object.fromEntries(Object.entries({entry,step,exit,pair}).map(([k,a])=>[k,{cells:a.length,applicable:a.filter(x=>x.applicable).length,failures:a.filter(x=>!x.pass).length}])),
   cycles:[{states:[[0,1],[0,1]],labels:[9]},{states:[[1,0],[1,0]],labels:[9]},{states:[[0,1],[1,1],[1,0],[0,0],[0,1]],labels:[14,14,4,4]}],
   qualification:"Closed arithmetic laws only. Cycles prohibit inference of a uniform distance bound from this automaton; they are not certified full symmetric trajectories."};
}
