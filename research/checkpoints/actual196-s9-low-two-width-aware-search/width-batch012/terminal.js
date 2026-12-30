// Conditional research labels, not an accepted exclusion theorem.
const reserved = new Set(["9,9,15,7","4,9,17,13","4,14,17,3","2,4,18,16","2,7,8,11","1,2,9,8","11,5,3,8","11,5,3,17","11,5,12,8","11,5,12,17","11,14,3,8","11,14,3,17","11,14,12,8","11,14,12,17"]);
function terminal(w){
 if(w[0]===3&&w[1]===2)return"accepted_three_two_width5";
 if(w[0]===12&&w[1]===9&&w[2]<=9)return"accepted_twelve_nine_small";
 if(w[0]===2&&w[1]===0&&w[2]<=14)return"accepted_two_zero_bounded";
 if((w[0]===4&&w[1]===0)||(w[0]===8&&w[1]===0)||(w[0]===16&&w[1]===1))return"M193_pending_zero_chain";
 if(w[0]===12&&w[1]===8)return"M193_pending_twelve_eight";
 if(w[0]===12&&w[1]===17&&w[2]===18)return"M193_pending_twelve_seventeen_eighteen";
 if(w[0]===6&&w[1]===4&&w[2]<=14)return"accepted_six_four";
 if(w.join(",")==="6,13,13,6"||w.join(",")==="13,7,7,13")return"actual_width4_seed_boundary";
 if((w[0]===3&&w[1]===11&&w[2]===17)||(w[0]===7&&w[1]===3&&w[2]===16)||(w[0]===14&&w[1]===7&&w[2]===13))return"M193_pending_high_chain_width5";
 if((w[0]===1&&!(w[1]<=10&&w[2]<=18&&(w[1]!==0||w[2]>=9)&&(w[1]===0||(w[1]<=w[2]+2&&w[2]<=w[1]+9))))||(w[0]===3&&w[1]>=13))return"known_short_guard";
 if(w[0]===3&&w[1]===10&&w[2]<6)return"accepted_three_ten_small";
 if(reserved.has(w.join(",")))return w.join(",")==="9,9,15,7"?"reserved_R4_return":"reserved_R4_component";
 return null;
}
module.exports = {terminal};

const priorTerminal = module.exports.terminal;
module.exports.terminal = function(w){ if((w[0]===7&&w[1]===4&&w[2]===10)||(w[0]===14&&w[1]===9&&w[2]===1)||(w[0]===5&&w[1]===4&&w[2]===11))return 'M193_pending_7410_1491_5411'; return priorTerminal(w); };

const priorWithPending = module.exports.terminal;
module.exports.terminal = function(w){if(w[0]===11&&w[1]===14&&w[2]===3)return 'accepted_eleven_fourteen_three_width4';return priorWithPending(w);};
