"use strict";
if(!Array.isArray(P)||P.length!==4)throw Error("Four exact parts required");
const seen=new Map();for(const p of P){if(p.schema!=="p196.retained.a0-local-v2.input-part.v1"||!Number.isInteger(p.part)||seen.has(p.part))throw Error("Invalid part");seen.set(p.part,p);}
if([...seen.keys()].sort().join(",")!=="0,1,2,3")throw Error("Incomplete parts");
const all={};for(let i=0;i<4;i++)for(const[k,v]of Object.entries(seen.get(i).data)){if(Object.hasOwn(all,k))throw Error("Duplicate input field");all[k]=v;}
const order=seen.get(0).top_level_order;if(!Array.isArray(order)||new Set(order).size!==order.length||Object.keys(all).length!==order.length||order.some(k=>!Object.hasOwn(all,k)))throw Error("Bad input order");
return Object.fromEntries(order.map(k=>[k,all[k]]));