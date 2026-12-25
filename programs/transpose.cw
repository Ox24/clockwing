// Row-major input and output. The column index becomes a row index.
fn transpose[N in 1..=4](rows: [[i8; N]; N]) -> [[i8; N]; N] budget 4 * N * N ops
    ensures { all i in 0..N { all j in 0..N { result[j][i] == rows[i][j] } } }
{
    return map column in 0..N { map row in rows { row[column] } };
}

fn twice[N in 1..=4](rows: [[i8; N]; N]) -> [[i8; N]; N]
    ensures { result == rows }
{
    return transpose[N](transpose[N](rows));
}

entry transpose[4] every 1ms deadline 158us fallback [[0; 4]; 4];
