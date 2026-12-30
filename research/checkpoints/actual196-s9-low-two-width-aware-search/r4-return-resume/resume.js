"use strict";
module.exports = function resume(s,rows,w,inv,terminal,maxNew,maxStates){
 const z={...s,queue:s.queue.slice(),parents:s.parents.slice(),modes:s.modes.slice(),terminals:s.terminals.slice()},by=new Map(rows.map(r=>[r[0],r])),seen=new Set(z.queue),cache=new Map(),seeds=new Set([w.enc([6,13,13,6]),w.enc([13,7,7,13])]);let added=0,visited=0,fw=0,reused=0;
 const ok=(a,c,b,k,m)=>{if(k===9)return c===9;const id=b*5+k-4;let f=cache.get(id);if(!cache.has(id)){f=w.forward(b,k);cache.set(id,f);fw++;}return f!==null&&f[1]===k+m&&(c===9?f[1]>=9:f[1]===c)&&f[0]===a;};
 while(z.cursor<z.queue.length&&added<maxNew&&visited<maxStates){const ix=z.cursor++,id=z.queue[ix],a=Math.floor(id/6),c=4+id%6;visited++;let why=terminal(w.dec(a));if(c===4)why=seeds.has(a)?"actual_width4_seed_boundary":"non_actual_width4";else if(why==="actual_width4_seed_boundary")why=null;
 if(c===8&&why==="reserved_R4_return")why="Root95_pending_R4_width8_nonhit";
 if(why==="reserved_R4_component")why=null;
 if(c===9&&why==="reserved_R4_return")why="open_R4_return";
 if(why){z.terminals.push([id,why]);if(why==="actual_width4_seed_boundary"||why.startsWith("reserved_R4")){z.boundary={index:ix,state:id,reason:why};break;}continue;}
 let r=by.get(a);if(!r){const x=inv(w.dec(a));r=[a,x.ng.map(w.enc),x.g.map(w.enc)];rows.push(r);by.set(a,r);added++;}else reused++;
 for(let m=0;m<2;m++)for(const b of r[m+1])for(const k of(c===9?(m===0?[9]:[8,9]):[c-m])){if(k<4||!ok(a,c,b,k,m)){z.filtered_edges++;continue;}z.kept_edges++;const h=b*6+k-4;if(!seen.has(h)){seen.add(h);z.queue.push(h);z.parents.push(ix);z.modes.push(m);}}
 }z.row_count=rows.length;z.new_calls+=added;z.small_forward_calls+=fw;z.last_batch={new_rows:added,cached_row_uses:reused,processed_states:visited,small_forward_calls:fw};return z;
};
