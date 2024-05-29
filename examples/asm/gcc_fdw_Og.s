.text 

.global main

f:      movl    $0, %eax
.L2:    addq    %rdi, %rax
        subq    $1, %rdi
        jne     .L2
        ret

main:   pushq   %rbx
        xorq    %rax, %rax
        popq    %rbx
        ret
        