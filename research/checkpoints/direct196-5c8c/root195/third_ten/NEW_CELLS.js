return function cells() {
 const ng=(x,l,h,y,a,b)=>x<=18&&a<2&&b<2&&a===Math.floor((x+l)/10)&&h===Math.floor((x+b)/10)&&y+10*(a+h)===2*x+l+b;
 const solutions={eighteen:[],zero:[],nine:[],high_ten:[]};
 for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){
  if(ng(x,0,0,18,a,b))solutions.eighteen.push([x,a,b]);
  for(let p=0;p<2;p++){if(ng(x,0,p,0,a,b))solutions.zero.push([p,x,a,b]);if(ng(x,p,0,9,a,b))solutions.nine.push([p,x,a,b]);}
 }
 for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let z=0;z<2;z++)for(let r=0;r<2;r++)
  if(b<=c&&c<=z&&10===9+(1-c)*z&&(c!==0||r===z))solutions.high_ten.push([b,c,z,r]);
 const expected={eighteen:[[9,0,0]],zero:[[0,0,0,0],[1,10,1,0]],nine:[[0,4,0,1],[1,4,0,0],[1,9,1,0]],high_ten:[[0,0,1,1]]};
 const sort=a=>JSON.stringify(a.map(x=>JSON.stringify(x)).sort());
 const checks=Object.keys(expected).map(k=>({name:k,pass:sort(solutions[k])===sort(expected[k])}));
 const profiles=[];for(const[a,c]of[[0,0],[1,0],[1,1]]){
  const q=[7,9,5,2+4*a,10*a,4+5*c],y=[14,18,10,4+9*a,0,9],low=[0,0,0,0,0,a,c],far=[0,0,0,0,a,0,1-a];
  const pass=q.every((x,i)=>ng(x,low[i],far[i],y[i],low[i+1],far[i+1]));
  profiles.push({a,c,q,y,low,far,pass});checks.push({name:"complete_selected_ports_"+a+c,pass});
 }
 return{schema:"p196.root195.third-ten-new-cells.v1",checked:checks.length,failed:checks.filter(x=>!x.pass).length,checks,solutions,profiles,qualification:"Only three new scalar lemma domains, high10 specialization, and three coupled boundary profiles. No full-word occurrence, old inverse-layer execution, provider replay or Lean result."};
};