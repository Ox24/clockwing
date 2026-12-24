// The queue holds four independent, unsigned payloads.
const CAPACITY = 4;
type Slots = [u8; CAPACITY];
type Count = int[0..=4];

enum Action { Send, Take, Clear }
enum Outcome { Stored, Received, Empty, Full, Cleared, Unavailable }
struct Reply { status: Outcome, data: u8?, size: Count }
