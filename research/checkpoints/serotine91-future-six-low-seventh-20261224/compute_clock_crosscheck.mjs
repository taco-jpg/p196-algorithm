function futureSeven(prefixes,forward,clock){
const results=[];let calls=0;
for(const p of prefixes)for(let x=0;x<=18;x++){
const start=[...p,x];let paths=[{states:[start],boundaries:[],growth:[]}];
for(let i=0;i<clock.length;i++){const next=[];for(const path of paths)for(let b=0;b<2;b++){calls++;const z=forward(path.states.at(-1),b);if(z.g!==clock[i])continue;next.push({states:[...path.states,z.p],boundaries:[...path.boundaries,b],growth:[...path.growth,z.g]});}paths=next;}
const weak=paths.filter(p=>p.states[7][0]>=2&&p.states[7].every(a=>a%2===0));
const strong=weak.filter(p=>p.states[3][0]===11&&p.states[6].every(a=>a<=9));
results.push({prefix:p,seventh:x,clock_paths:paths.length,even_terminal_paths:weak.length,necessary_palindrome_paths:strong.length,witnesses:strong});
}
return{results,summary:{starts:results.length,forward_calls:calls,groups:prefixes.map(p=>({prefix:p,weak_values:results.filter(r=>JSON.stringify(r.prefix)===JSON.stringify(p)&&r.even_terminal_paths).map(r=>r.seventh),strong_values:results.filter(r=>JSON.stringify(r.prefix)===JSON.stringify(p)&&r.necessary_palindrome_paths).map(r=>r.seventh)}))}};
}
export { futureSeven };
