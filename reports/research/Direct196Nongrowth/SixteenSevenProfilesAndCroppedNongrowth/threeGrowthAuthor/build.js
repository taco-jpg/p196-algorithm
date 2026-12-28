"use strict";
function build(I){return Object.fromEntries(["generic","genericAudit","consumer","consumerAudit"].map(k=>[k,I.bodies[k]]));}
