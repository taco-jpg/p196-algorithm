function reconstructSource(packet) {
  if (packet.status !== "NEW_METADATA_EXTRACTED_FROM_EXACT_PUBLISHED_SOURCE") throw Error("Unexpected source segmentation");
  let end = 0;
  for (const [i, segment] of packet.segments.entries()) {
    if (segment.index !== i || segment.start_character !== end || segment.end_character !== end + segment.text.length) throw Error("Noncontiguous exact segment");
    end = segment.end_character;
  }
  return packet.segments.map(segment => segment.text).join("");
}
