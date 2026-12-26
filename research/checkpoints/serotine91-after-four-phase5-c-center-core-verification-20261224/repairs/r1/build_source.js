(original, delta) => { if(original.split(delta.before).length!==2) throw Error('repair site is not unique'); return original.replace(delta.before,delta.after); }
