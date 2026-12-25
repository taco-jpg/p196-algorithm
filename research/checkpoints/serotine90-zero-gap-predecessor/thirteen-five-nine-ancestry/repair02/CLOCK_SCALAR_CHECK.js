(function () {
const cases={first:[],second:[],fourth:[]};
for(let x=0;x<=18;x++)for(let u=0;u<=1;u++)for(let h=0;h<=1;h++)for(let z=0;z<=1;z++){
 if(u===Math.floor((x+1)/10)&&h===Math.floor((x+z)/10)&&12===(x+1)%10+(15+h)%10){if(!((x===6&&u===0&&h===0)||(x===15&&u===1&&h===1)))throw Error("First scalar counterexample");cases.first.push({x,u,h,z});}
 for(const [p,l] of [[6,0],[15,1]])if(u===Math.floor((x+l)/10)&&h===Math.floor((x+z)/10)&&14===(x+l)%10+(p+h)%10){if(!((x===8&&u===0&&h===0)||(x===17&&u===1&&h===1)))throw Error("Second scalar counterexample");cases.second.push({p,l,x,u,h,z});}
 for(const [p,l] of [[8,0],[17,1]])if(u===Math.floor((x+l)/10)&&h===Math.floor((x+z)/10)){const y=(x+l)%10+(p+h)%10;if(y<7||(y===9&&!((x===1&&u===0&&h===0)||(x===10&&u===1&&h===1))))throw Error("Fourth scalar counterexample");cases.fourth.push({p,l,x,u,h,z,y});}
}
return {schema:"p196-clock-repair02-pure-natural-scalar-arithmetic-v1",status:"FINITE_ARITHMETIC_PASS_LEAN_PENDING",bounds:{x:[0,18],u:[0,1],h:[0,1],z:[0,1]},accepted_cases:cases,counts:Object.fromEntries(Object.entries(cases).map(([k,v])=>[k,v.length])),original196:"UNRESOLVED"};
})()
