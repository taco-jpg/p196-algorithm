function terminalNineCombined(roots,targets) {
 const dedupLast=ps=>{const seen=new Set(),r=[];for(let i=ps.length-1;i>=0;i--){const k=ps[i].join(",");if(!seen.has(k)){seen.add(k);r.push(ps[i]);}}return r.reverse();};
 const layers=[targets];for(let k=1;k<=13;k++)layers.push(dedupLast(layers.at(-1).flatMap(roots)));
 return layers;
}
