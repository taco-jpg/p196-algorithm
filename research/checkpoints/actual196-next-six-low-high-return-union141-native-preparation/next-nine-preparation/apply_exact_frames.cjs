"use strict";
function apply(base,frames){let text=base;for(const f of frames){const n=text.split(f.before).length-1;if(n!==f.count)throw Error(f.id+": expected "+f.count+", got "+n);text=text.split(f.before).join(f.after);}return text;}
function reverse(current,frames){let text=current;for(const f of [...frames].reverse()){const n=text.split(f.after).length-1;if(n!==f.count)throw Error("reverse "+f.id+": expected "+f.count+", got "+n);text=text.split(f.after).join(f.before);}return text;}
module.exports={apply,reverse};
